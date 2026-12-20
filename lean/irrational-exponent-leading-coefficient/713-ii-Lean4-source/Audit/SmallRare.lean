module

public import Audit.SmallFees

/-! Sum the two possible witness roles and the two possible next coordinates, even if their values happen to be the same. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable [Fintype W]

theorem on_filter {P : E → Prop} {d : DecidablePred P} {e : E} :
    e ∈ @Finset.filter E P d S ↔ e ∈ S ∧ P e := by simp only [mem_filter]

theorem sub_filter {P : E → Prop} {d : DecidablePred P} (h : T ⊆ S) :
    @Finset.filter E P d T ⊆ S := fun _ he => h (on_filter.mp he).1

theorem two_hits (f g : E → W) {w : W} (h : T ⊆ S)
    (ht : ∀ e ∈ T, atSide p b e=s ∧ (f e=w ∨ g e=w)) :
    T.card ≤ most S (atSide p b) f s + most S (atSide p b) g s := by
  apply le_trans _ (Nat.add_le_add (hit_le _ _ _ _ w) (hit_le _ _ _ _ w))
  unfold hit
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro e he
  obtain ⟨hx,hy|hy⟩ := ht e he
  · exact mem_union_left _ (on_filter.mpr ⟨h he,hx,hy⟩)
  · exact mem_union_right _ (on_filter.mpr ⟨h he,hx,hy⟩)

theorem edge (p : E → Twin W) (h : T ⊆ S) (b : Bool) (s : W × W) (w : W ⊕ W) :
    Darts.billAt (network p) T b s (fun _ e => w ∈ (network p).lab e) ≤ amount S p b s := by
  simp only [Darts.billAt,network,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  unfold amount
  apply le_trans _ (Nat.le_add_right _ _)
  rcases w with w|w
  · apply le_trans _ (Nat.le_add_right _ _)
    apply le_trans _ (hit_le _ _ _ _ w)
    apply card_le_card
    intro e he
    obtain ⟨ht,hx,hw⟩ := on_filter.mp he
    simp at hw
    exact on_filter.mpr ⟨h ht,hx,hw.symm⟩
  · apply le_trans _ (Nat.le_add_left _ _)
    apply two_hits _ _ (w:=w) (sub_filter h)
    intro e he
    obtain ⟨_,hx,hw⟩ := on_filter.mp he
    simp at hw
    exact ⟨hx,hw.imp Eq.symm Eq.symm⟩

theorem tag (p : E → Twin W) (h : T ⊆ S) (b : Bool) (s : W × W) (w : W) :
    Darts.billAt (network p) T b s
      (fun j e => w ∈ (network p).tag ((network p).loc (!j) e)) ≤ amount S p b s := by
  simp only [Darts.billAt,network,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  unfold amount
  apply le_trans _ (Nat.le_add_left _ _)
  apply two_hits _ _ (w:=w) (sub_filter h)
  intro e he
  obtain ⟨_,hx,hw⟩ := on_filter.mp he
  simp at hw
  exact ⟨hx,hw.imp Eq.symm Eq.symm⟩

theorem rare (h : T ⊆ S) (hf : ∀ b, ∀ s ∈ locations T (atSide p b),
    (amount S p b s:ℝ) ≤ ρ*Darts.total (network p) T b s) :
    Darts.Rare (network p) T 3 ρ := by
  refine ⟨?_,?_,fun b s hs w => (edge p h b s w).trans (hf _ _ hs),
    fun b s hs w => (tag p h b s w).trans (hf _ _ hs)⟩
  · intro e _
    exact_mod_cast (three (Sum.inl (atZ p e))
      (Sum.inr (witness p false e)) (Sum.inr (witness p true e)))
  · intro b s _
    exact_mod_cast (two s.1 s.2).trans (by decide : 2 ≤ 3)

end Turaudit.Small
