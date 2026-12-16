module

public import Audit.PairCompletions

/-! All four critical deletions on the very same set of pairs. Only
the small-set second moment and the cutoff on F_v are inputs. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset
open scoped Classical
variable {X I : Type*} [Fintype X] (D : Board X I)

def deletion (H : ℕ) (R t : ℝ) : ℝ :=
  (Fintype.card X:ℝ)*D.u^2 * ((H:ℝ)^2*R/t) * ((D.d:ℝ)*D.p*(D.u* (D.p:ℝ)^2))

theorem deletion_le {T : Finset (Edge X I)} {H : ℕ} {R t : ℝ}
    (hT : ∀ e ∈ T, Legal D e ∧ Truncated D H e)
    (hR : 0 ≤ R) (hm : Moment D R) (ht : 0 < t) (a : Slot) :
    ((Boundary.removed T (key a) (Q D H) t).card:ℝ) ≤ deletion D H R t := by
  apply le_trans (Boundary.one_position T (keys D) univ (key a) (Q D H)
    (D:=(H:ℝ)^2*R) (L:=(factor D:ℝ)) ht (Nat.cast_nonneg _)
    (fun e he => ⟨good_key D (hT e he).1 a,mem_univ _⟩)
    (fun _ hk => moment_weight D hm H hk)
    (fun k _ x _ _ => by
      apply le_trans _ (completion D hT a k x)
      apply le_of_eq
      apply congrArg (fun S : Finset (Edge X I) => (S.card:ℝ))
      ext e
      simp only [mem_filter]))
  unfold deletion factor
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast keys_le D

theorem critical_prune {T : Finset (Edge X I)} {H : ℕ} {R t : ℝ}
    (hT : ∀ e ∈ T, Legal D e ∧ Truncated D H e)
    (hR : 0 ≤ R) (hm : Moment D R) (ht : 0 < t) :
    ∃ S : Finset (Edge X I), S ⊆ T ∧ ((T \ S).card:ℝ) ≤ 4 * deletion D H R t ∧
      ∀ (a : Slot) (s : State X I) (i : I), ((fibre S a s i).card:ℝ) ≤ t* (D.p:ℝ)^2 := by
  obtain ⟨S,hsub,hsize,hkeep⟩ := Boundary.four_positions T key (fun _ => Q D H)
    t (deletion D H R t) (deletion_le D hT hR hm ht)
  refine ⟨S,hsub,hsize,?_⟩
  intro a s i
  refine Boundary.prescribed S (key a) (Q D H) ht.le (fun e he => hkeep e he a)
    (fibre S a s i) (filter_subset _ _) ?_
  intro e he
  exact local_count D (fun f hf => hT f (hsub hf)) he

end Turaudit.Pairing
