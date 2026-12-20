module

public import Audit.CubicCharge

/-! Local third moments for all ordered distinct triples and pairs. Both orientations are controlled by a constant fixed before the host. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset SimpleGraph Rect
open scoped Classical
variable {W P L : Type*} [Fintype W] [Fintype P] [Fintype L]
    {n : ℕ} {hn : R0.Legal n} {J : Reln W} {G : SimpleGraph W} {I : P → L → Prop}

def coeff (n b : ℕ) := 2*cutoff n b^2+128*demand n (4*b)^2+(192*(4*b))^2
def bound (n b : ℕ) := 5*(2*coeff n b+1)

theorem once (e : Glue.Edge I) (h : Inside G J)
    (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G) :
    let b := Glue.avoidSize (Glue.small hn) I
    let q := demand n (4*b)
    2*third (rev J) ≤ third J+2*cutoff n b^2*first (rev J)+
      (128*q^2+(192*(4*b))^2)*first J := by
  intro b q
  have hl : third (rev J) ≤ cutoff n b^2*first (rev J) +
      64*∑ v, (exceptional hn G (4*b) q J v).card := by
    rw [third,first,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun v _ => at_base e h hf le_rfl v)
  have hh := hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 64 (charges hn G (4*b) q J)) _)
  have he := absorb J (192*(4*b))
  linarith only [hh,he]

theorem triples (e : Glue.Edge I) (h : Inside G J)
    (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G) :
    third J + third (rev J) ≤
      coeff n (Glue.avoidSize (Glue.small hn) I) * (first J + first (rev J)) := by
  have h₁ := once e h hf
  have h₂ := once e h.dual hf
  simp only [rev_rev] at h₂
  unfold coeff
  linarith only [h₁,h₂]

theorem local_triples (e : Glue.Edge I) (h : Inside G J)
    (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G)
    {D : ℕ} (hd : ∀ x, deg J x ≤ D) (ht : ∀ x, deg (rev J) x ≤ D) :
    third J + third (rev J) ≤
      2*coeff n (Glue.avoidSize (Glue.small hn) I)*(edges J*D^2) := by
  have hh := first_bound (rev J) hd
  rw [edges_rev] at hh
  exact (triples e h hf).trans ((Nat.mul_le_mul_left _
    (Nat.add_le_add (first_bound J ht) hh)).trans (le_of_eq (by ring)))

theorem local_pairs (e : Glue.Edge I)
    (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G) :
    PairCubic G (bound n (Glue.avoidSize (Glue.small hn) I)) := by
  intro J h D hd ht
  have hu := (Nat.le_add_left _ _).trans (local_triples e h hf hd ht)
  unfold bound
  exact (pair_bound J ht).trans ((Nat.mul_le_mul_left _
    (Nat.add_le_add_right hu _)).trans (le_of_eq (by ring)))

end Turaudit.Cubic
