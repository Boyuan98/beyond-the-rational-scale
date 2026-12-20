module

public import Audit.WordStates

/-! The weighted walk theorem applies with label sizes bounded by five and a traffic fraction of five divided by the minimum degree. -/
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

theorem on_filter {X : Type*} {P : X → Prop} {d : DecidablePred P} {L : Finset X} {e : X} :
    e ∈ @Finset.filter X P d L ↔ e ∈ L ∧ P e := by simp only [mem_filter]

theorem on_image {X Y : Type*} {d : DecidableEq Y} {f : X → Y} {L : Finset X} {y : Y} :
    y ∈ @Finset.image X Y d f L ↔ ∃ x ∈ L, f x=y := by simp only [mem_image]

def Active (R : Finset (Arrow W)) (d : ℝ) :=
  ∀ b, ∀ u ∈ R.image (atSide b), d ≤ Peel.degree (atSide b) (fun _ => 1) R u

theorem Family.valid (h : Family T i w S) : Darts.Valid (net W) S :=
  ⟨fun _ _ => zero_lt_one,fun _ he => (h _ he).adjacent⟩

omit [Fintype W] in
theorem bill_eq (S : Finset (Arrow W)) (b : Bool) (a : Node W) (P : Bool → Arrow W → Prop) :
    Darts.billAt (net W) S b a P = ((S.filter fun e => atSide b e=a ∧ P b e).card:ℝ) := by
  unfold Darts.billAt
  simp only [show (net W).w=(fun _ => 1) from rfl,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext e
  exact ⟨fun h => on_filter.mpr (on_filter.mp h),fun h => on_filter.mpr (on_filter.mp h)⟩

omit [Fintype W] in
theorem total_eq (S : Finset (Arrow W)) (b : Bool) (a : Node W) :
    Darts.total (net W) S b a = Peel.degree (atSide b) (fun _ => 1) S a := by
  simp [Darts.total,Darts.billAt,net,Peel.degree]
  congr 1
  ext e
  simp only [mem_filter]

theorem Family.rare (h : Family T i w S) {d : ℝ} (hd : 0 < d) (hu : Active S d) :
    Darts.Rare (net W) S 5 (5/d) := by
  have hh (b : Bool) (a : Node W) (ha : a ∈ S.image (atSide b)) :
      5 ≤ 5/d*Darts.total (net W) S b a := by
    rw [total_eq]
    exact (div_mul_cancel₀ (5:ℝ) hd.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (hu b a ha) (by positivity))
  refine ⟨fun e _ => ?_,fun b a _ => ?_,?_,?_⟩
  · change ((label e).card:ℝ) ≤ 5
    exact_mod_cast label_size e
  · change ((tag a).card:ℝ) ≤ 5
    exact_mod_cast (tag_size a).trans (by decide : 2≤5)
  · intro b a ha z
    rw [bill_eq]
    apply le_trans _ (hh b a (on_image.mpr (on_image.mp ha)))
    rw [Nat.cast_le_ofNat]
    apply le_trans _ (h.path_count b a z)
    apply card_le_card
    intro e he
    exact on_filter.mpr (on_filter.mp he)
  · intro b a ha z
    rw [bill_eq]
    apply le_trans _ (hh b a (on_image.mpr (on_image.mp ha)))
    rw [Nat.cast_le_ofNat]
    apply le_trans _ ((h.tag_count b a z).trans (by decide : 2≤5))
    apply card_le_card
    intro e he
    exact on_filter.mpr (on_filter.mp he)

end Turaudit.Transport
