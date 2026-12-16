module

public import Audit.WordRare

/-! Prune states of low degree, then use a 1000-edge cyclic walk. This keeps the arithmetic of the walk criterion separate from the combinatorial argument. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {e f : Arrow W} {S R : Finset (Arrow W)}
variable {N b₀ ρ : ℝ}

def Ready (M d : ℝ) : Prop :=
  ∀ n : ℕ, (n:ℝ) ≤ 2*M →
    (2*((2*(499+1):ℕ):ℝ)^2*(5*(5/d)))^(499+1)*(n:ℝ) < 1

theorem Family.loop (h : Family T i w S) {M d : ℝ} (hm : 0 ≤ M) (hd : 0<d)
    (h₀ : ∀ b, ((S.image (atSide b)).card:ℝ) ≤ M) (hw : Ready M d)
    (hs : 10*M*d < (S.card:ℝ)) : ∃ R ⊆ S, Darts.Loop (net W) R 1000 := by
  have hp : (0:ℝ)<S.card := lt_of_le_of_lt (by positivity) hs
  have fee (b : Bool) {d' : DecidableEq (Node W)} :
      10*((@Finset.image _ _ d' (atSide b) S).card:ℝ)*d ≤ ∑ _ ∈ S, (1:ℝ) := by
    have hh : ((@Finset.image _ _ d' (atSide b) S).card:ℝ) ≤ M := by
      refine le_trans ?_ (h₀ b)
      exact Nat.cast_le.mpr (card_le_card fun _ he => on_image.mpr (on_image.mp he))
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by norm_num)) hd.le).trans hs.le
  obtain ⟨R,hr,hne,_,hl,hu⟩ := Peel.two_tests (atSide false) (atSide true)
    (fun _ => (1:ℝ)) (Subset.refl S) (fun _ _ => zero_le_one) hd.le hd.le (fee false)
    (fee true) (by simp;linarith)
  have ha : Active R d := by
    rintro (_|_) a he
    · exact (hl a (on_image.mpr (on_image.mp he))).1
    · exact (hu a (on_image.mpr (on_image.mp he))).1
  have hf := h.sub hr
  have hb (b : Bool) : ((R.image (atSide b)).card:ℝ) ≤ M :=
    (Nat.cast_le.mpr (card_le_card (image_mono _ hr))).trans (h₀ b)
  have hv : (Fintype.card (Darts.Vert (net W) R):ℝ) ≤ 2*M := by
    rw [Darts.support_size,Nat.cast_add,two_mul]
    have hi (b : Bool) {d' : DecidableEq (Node W)} :
        ((@Finset.image _ _ d' ((net W).loc b) R).card:ℝ) ≤ M := by
      refine le_trans ?_ (hb b)
      exact Nat.cast_le.mpr (card_le_card fun _ he => on_image.mpr (on_image.mp he))
    exact add_le_add (hi true) (hi false)
  exact ⟨R,hr,Darts.loop _ _ hf.valid (hf.rare hd ha) hne
    (by norm_num) (by positivity) 499 (hw _ hv)⟩

end Turaudit.Transport
