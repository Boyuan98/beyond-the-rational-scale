import KWZ.FamilySlots
import KWZ.Transition

/-! # Length-dependent transition bound for the family -/
namespace KWZ.Family
open SimpleGraph Finset KWZ.Walk KWZ.Transition
open KWZ.Fixed (Site)
open scoped Classical
noncomputable section
variable {m : ℕ} {X : Type*} {G : SimpleGraph X} {w : Weight X}

theorem embed (h : Sound G w) (hc : Cycle (paired w) resident colors (m+1)) : ¬ (H m).Free G := by
  obtain ⟨f,hsep,hlink,hweight⟩ := hc
  let z := fun i => atSite (f i).1 (f i).2.2
  have hi (i j : Fin (m+1)) (s t : Site) (he : z i s = z j t) : i = j ∧ s = t := by
    have hx := atSite_mem (f i).1 (f i).2.1 (f i).2.2 s
    have hy := atSite_mem (f j).1 (f j).2.1 (f j).2.2 t
    have hij := hsep i j (z i s) hx (he.symm ▸ hy)
    subst j
    refine ⟨rfl,?_⟩
    unfold z at he
    rw [atSite_get _ (f i).2.1, atSite_get _ (f i).2.1] at he
    exact ord_inj ((List.nodup_iff_injective_get.mp (h.shape (hweight i)).1) he)
  apply embed_slots _ (fun i j s t _ _ => hi i j s t)
  intro b r c
  have he := hlink (index b) (next b) (index_link b)
  obtain ⟨_,hx,hy⟩ := h.shape (hweight (index b))
  have hu := hx.2 c
  have hv := hy.2 c
  unfold z
  rw [← he]
  cases r with
  | false =>
    refine ⟨hu.1,hu.2.1,?_⟩
    cases b with
    | inl i => exact hu.2.2.1
    | inr u => exact hu.2.2.2
  | true =>
    refine ⟨hv.1,hv.2.1,?_⟩
    cases b <;> exact hv.2.2.1


variable [Fintype X] {T U : ℝ}

theorem transition_bound (hm : Odd m) (hg : (H m).Free G) (h : Limits G w T U)
    {b : ℝ} (hb : 0 < b) (hd : (Fintype.card X : ℝ)^2 ≤ b^(m+1))
    (hc : ((m+1:ℕ):ℝ)^2*(4*6*4096)*b^2 < T) (ht : 1 ≤ T) (hn : 57600*U < Fintype.card X) :
    (total w)^2 < (Fintype.card X:ℝ)^3*U*T := by
  by_contra! hp
  have hpos (a : X × X) : 0 < threshold w T U a := by
    have hU : 0 < U := by linarith only [h.hu]
    exact div_pos (add_pos_of_nonneg_of_pos (h.raw_nn a) (mul_pos hU h.ht)) (by norm_num)
  have hd' : (Fintype.card (X × X):ℝ) ≤ b^(m+1) := by
    rw [Fintype.card_prod,Nat.cast_mul,← sq]
    exact hd
  have hx : (↑(m+1:ℕ):ℝ)^2 * (4*6*(4096/T)*b^2) < 1 := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,← mul_div_assoc,div_lt_iff₀ h.ht]
    linarith only [hc]
  obtain ⟨r,hr⟩ := hm
  exact embed h.toSound (pruned_cycle h.admissible (m := m+1) (r := r) (by omega) hb hd' hx
    (div_nonneg (by norm_num) h.ht.le) hpos (h.total_goal ht hn hp) h.vertices h.edges) hg


end
end KWZ.Family
