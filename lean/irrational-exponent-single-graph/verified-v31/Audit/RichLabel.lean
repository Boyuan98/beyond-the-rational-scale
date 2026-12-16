module

public import Audit.RichWeights

/-! At a fixed state, a prescribed third point costs at most M/k. The estimate uses the two different bounds on projected fibres. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} {T : Finset (Tri W)} {S : Finset (Pair W)} {M d k : ℕ}

theorem states (h : Groups T M d) (hs : S ⊆ pairs T) (b : Bool)
    (δ : DecidableEq (W × W)) : (@image _ _ δ (loc b) S).card ≤ M^2 := by
  have hu : @image _ _ δ (loc b) S ⊆ side T b ×ˢ side T b := by
    intro q hq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hq
    exact mem_product.mpr ⟨mem_image_of_mem _ (member (hs he) false),
      mem_image_of_mem _ (member (hs he) true)⟩
  apply le_trans (card_le_card hu)
  rw [card_product,sq]
  exact Nat.mul_le_mul (h.size b) (h.size b)

theorem fibre_bound (h : Groups T M d) (hd : Dense T k) (hs : S ⊆ pairs T)
    {b : Bool} {q : W × W} {x : W} (hl : ∀ e ∈ S, loc b e=q ∧ edge e=x) :
    S.card*k ≤ M*(FinCount.slice T label x).card := by
  have hu : S ⊆ fan T b (q.1,x) ×ˢ fan T b (q.2,x) := by
    intro e he
    obtain ⟨hj,hx⟩ := hl e he
    have h₁ := congrArg Prod.fst hj
    have h₂ := congrArg Prod.snd hj
    exact mem_product.mpr ⟨FinCount.mem.mpr ⟨member (hs he) false,Prod.ext h₁ hx⟩,
      FinCount.mem.mpr ⟨member (hs he) true,
        Prod.ext h₂ ((shared (hs he) true).trans hx)⟩⟩
  apply le_trans (Nat.mul_le_mul_right _ (card_le_card hu))
  rw [card_product,mul_assoc]
  exact Nat.mul_le_mul (fan_small h _ _) (fan_large hd _ _)

theorem weight_bound (h : Groups T M d) (hd : Dense T k) (hs : S ⊆ pairs T)
    {b : Bool} {q : W × W} {x : W} (hl : ∀ e ∈ S, loc b e=q ∧ edge e=x) :
    (k:ℝ)*mass T S ≤ M := by
  let c := (FinCount.slice T label x).card
  have he : mass T S = (S.card:ℝ) / c := by
    unfold mass
    calc
      _ = ∑ _ ∈ S, ((1:ℝ) / c) := by
        apply sum_congr rfl
        intro e he
        rw [cost,(hl _ he).2]
      _ = _ := by simp [div_eq_mul_inv]
  rw [he,← mul_div_assoc]
  by_cases hc : 0 < c
  · apply (div_le_iff₀ (Nat.cast_pos.mpr hc : (0:ℝ) < c)).mpr
    rw [mul_comm]
    exact_mod_cast fibre_bound h hd hs hl
  · rw [Nat.eq_zero_of_not_pos hc,Nat.cast_zero,div_zero]
    exact Nat.cast_nonneg _

theorem label_bound (h : Groups T M d) (hd : Dense T k) (hs : S ⊆ pairs T)
    (b : Bool) (q : W × W) (x : W) :
    (k:ℝ)*Darts.billAt (table T) S b q (fun _ e => x ∈ (table T).lab e) ≤ M := by
  let A := S.filter fun e => loc b e=q ∧ edge e=x
  have he : Darts.billAt (table T) S b q (fun _ e => x ∈ (table T).lab e) = mass T A := by
    unfold Darts.billAt mass A
    simp only [table]
    congr 1
    have eq (p : Pair W → Prop) (δ : DecidablePred p) :
        @filter _ p δ S = S.filter p := by
      rw [Subsingleton.elim δ (fun e => Classical.propDecidable (p e))]
    rw [eq,eq (fun e => loc b e=q ∧ edge e=x)]
    ext e
    simp only [mem_filter,mem_singleton,eq_comm]
  rw [he]
  apply weight_bound (b:=b) (q:=q) (x:=x) h hd ((filter_subset _ _).trans hs)
  intro e he
  obtain ⟨_,hl,hx⟩ := mem_filter.mp he
  exact ⟨hl,hx⟩

end Turaudit.Rich
