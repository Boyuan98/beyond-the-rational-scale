import KWZ.Darts

/-!
# Deterministic degree pruning
Maximize an energy over all subsets. This gives both the required
minimum degree and the relative degree condition simultaneously.
-/
namespace KWZ.Walk
open Finset
open scoped Classical
noncomputable section

variable {V L E : Type*} [Fintype V] [Fintype E] [Fintype L]
  {w : Net V E} {v : V → Finset L} {l : E → Finset L} {s δ : ℝ}
  {m r : ℕ}

def inward (w : Net V E) (S : Finset V) (x : V) := ∑ y ∈ S, ∑ e, w x y e

def energy (w : Net V E) (g : V → ℝ) (S : Finset V) :=
  ∑ x ∈ S, inward w S x - 2 * ∑ x ∈ S, g x

omit [Fintype V] [Fintype L] in
lemma remove (hs : ∀ x y e, w x y e = w y x e) (hn : ∀ x y e, 0 ≤ w x y e)
    (g : V → ℝ) {S : Finset V} {x : V} (hx : x ∈ S) :
    energy w g S + 2*g x ≤ energy w g (S.erase x) + 2*inward w S x := by
  have he : ∑ y ∈ S.erase x, inward w S y =
      (∑ y ∈ S.erase x, inward w (S.erase x) y) + ∑ y ∈ S.erase x, ∑ e, w x y e := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    unfold inward
    simp only [hs x y]
    exact (sum_erase_add _ _ hx).symm
  have h' : (∑ y ∈ S.erase x, ∑ e, w x y e) ≤ inward w S x :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun y _ _ => sum_nonneg fun e _ => hn _ _ _)
  unfold energy
  rw [← sum_erase_add _ (inward w S) hx,← sum_erase_add _ g hx,he]
  linarith only [h']

lemma peel (hs : ∀ x y e, w x y e = w y x e) (hn : ∀ x y e, 0 ≤ w x y e)
    {g : V → ℝ} (hh : 2*∑ x, g x < ∑ x, row w x) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ x ∈ S, g x ≤ inward w S x := by
  obtain ⟨S,_,hS⟩ := exists_max_image univ (energy w g) univ_nonempty
  have hp : 0 < energy w g S :=
    lt_of_lt_of_le (sub_pos.mpr hh) (hS univ (mem_univ _))
  have he : S.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    simp [he,energy] at hp
  refine ⟨S,he,?_⟩
  intro x hx
  linarith only [hS (S.erase x) (mem_univ _),remove hs hn g hx]

def induced (w : Net V E) (S : Finset V) : Net S E := fun x y => w x y

omit [Fintype V] in
lemma induced_row (w : Net V E) (S : Finset V) (x : S) :
    row (induced w S) x = inward w S x := by
  unfold row induced inward
  exact (Finset.sum_attach S (fun y => ∑ e, w x y e)).trans rfl

lemma induced_avoid (hn : ∀ x y e, 0 ≤ w x y e) (p : V → V → E → Prop)
    (S : Finset V) (x : S) :
    avoid (induced w S) (fun x y e => p x y e) x ≤ avoid w p x := by
  change row (induced (restricted w p) S) x ≤ row (restricted w p) x
  rw [induced_row]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro y _ _
  apply sum_nonneg
  intro e _
  unfold restricted
  split
  · apply hn
  · exact le_rfl

theorem pruned_cycle (hg : Admissible w v l s) (he : m = 2*r+2)
    {b : ℝ} (hp : 0 < b) (hd : Fintype.card V ≤ b^m)
    (ht : (m:ℝ)^2 * (4*s*δ*b^2) < 1) (hδ : 0 ≤ δ)
    {g : V → ℝ} (hpos : ∀ x, 0 < g x) (hh : 2*∑ x, g x < ∑ x, row w x)
    (hv : ∀ a x, spread w (fun y => a ∈ v y) x ≤ δ * g x)
    (hl : ∀ a x, visible w (fun e => a ∈ l e) x ≤ δ * g x) :
    Cycle w v l m := by
  obtain ⟨S,hS,hg'⟩ := peel hg.symm hg.nn hh
  haveI : Nonempty S := hS.to_subtype
  have htr (x : S) : g x ≤ row (induced w S) x := by rw [induced_row]; exact hg' _ x.property
  have hb : Balanced (induced w S) (fun x => v x) l s δ := by
    refine ⟨⟨fun x y => hg.nn x y,fun x y => hg.symm x y,fun x => hg.source x,hg.payload,
      fun x y => hg.localV x y,fun x y => hg.localE x y⟩,fun x => (hpos _).trans_le (htr x),hδ,
      ?_,?_⟩
    · intro a x
      exact (induced_avoid hg.nn (fun _ y _ => a ∈ v y) S x).trans
        ((hv a x).trans (mul_le_mul_of_nonneg_left (htr x) hδ))
    · intro a x
      exact (induced_avoid hg.nn (fun _ _ e => a ∈ l e) S x).trans
        ((hl a x).trans (mul_le_mul_of_nonneg_left (htr x) hδ))
  have hcard : (Fintype.card S : ℝ) ≤ b^m :=
    le_trans (Nat.cast_le.mpr (Fintype.card_subtype_le _)) hd
  obtain ⟨f,hf,hi,hw⟩ := balanced_cycle hb he hp hcard ht
  exact ⟨fun i => (↑(f i).1, ↑(f i).2.1, (f i).2.2), hf,
    fun i j h => congrArg Subtype.val (hi i j h), hw⟩

end
end KWZ.Walk
