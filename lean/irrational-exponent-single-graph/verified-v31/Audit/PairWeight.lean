module

public import Audit.PairData

/-! Uniform weights in §14.6. F_v counts all selected rows through
the three points, not only the completions that survived the colouring. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset
open scoped Classical
variable {X I : Type*} [Fintype X] (D : Board X I)

def keys : Finset (Key X I) :=
  choices univ fun v => choices (D.N v) fun i =>
    (D.N v).filter fun c => (lines D i c).card ≤ D.p

theorem keys_le : (keys D).card ≤ Fintype.card X * D.u^2 := by
  rw [← card_univ,sq]
  apply choices_le
  intro v _
  apply le_trans _ (Nat.mul_le_mul_right D.u (D.width v))
  apply choices_le
  exact fun i _ => (card_filter_le _ _).trans (D.width v)

theorem good_key {e : Edge X I} (he : Legal D e) (a : Slot) :
    (key a e).1 ∈ keys D :=
  mem_choices.mpr ⟨mem_univ _,mem_choices.mpr ⟨he.wit a.2,
    mem_filter.mpr ⟨he.c,(on_short D (he.common a.2)).2.2⟩⟩⟩

omit [Fintype X] in
def hits (k : Key X I) (j : I) : Finset X :=
  (D.sel k.1).filter fun z => k.2.1 ∈ D.N z ∧ j ∈ D.N z ∧ k.2.2 ∈ D.N z

omit [Fintype X] in
theorem hits_swap (v : X) (i j c : I) :
    hits D (v,i,c) j = hits D (v,j,c) i := by
  ext z
  simp only [hits,mem_filter]
  exact and_congr_right' (and_left_comm)

omit [Fintype X] in
def candidates (H : ℕ) (k : Key X I) : Finset I :=
  (D.N k.1).filter fun j => 0 < (hits D k j).card ∧ (hits D k j).card ≤ H

theorem candidates_le (H : ℕ) {k : Key X I} (hk : k ∈ keys D) :
    (candidates D H k).card ≤ D.p*D.d := by
  rcases k with ⟨v,i,c⟩
  have hcap := (mem_filter.mp (mem_choices.mp (mem_choices.mp hk).2).2).2
  let Y := (D.sel v) ∩ lines D i c
  apply Boundary.small _ Y (fun z => D.N v ∩ D.N z)
  · intro j hj
    obtain ⟨hv,hpos,_⟩ := mem_filter.mp hj
    obtain ⟨z,hz⟩ := card_pos.mp hpos
    obtain ⟨hs,hi,hj,hc⟩ := mem_filter.mp hz
    exact ⟨z,mem_inter.mpr ⟨hs,mem_filter.mpr ⟨mem_univ _,hi,hc⟩⟩,mem_inter.mpr ⟨hv,hj⟩⟩
  · exact (card_le_card inter_subset_right).trans hcap
  · exact fun z hz => D.width_sel v z (mem_inter.mp hz).1

omit [Fintype X] in
def branches (H : ℕ) (k : Key X I) (x : X) :=
  choices ((candidates D H k).filter fun j => j ∈ D.N x) (hits D k)

omit [Fintype X] in
def Q (H : ℕ) (k : Key X I) (x : X) : ℝ := (branches D H k x).card

omit [Fintype X] in
theorem Q_eq (H : ℕ) (k : Key X I) (x : X) :
    Q D H k x = Boundary.q (candidates D H k) (fun j => (hits D k j).card)
      (fun x j => j ∈ D.N x) x := by
  simp only [Q,branches,card_choices,Boundary.q,Nat.cast_sum]

def Moment (R : ℝ) : Prop :=
  ∀ V : Finset I, V.card ≤ D.p*D.d →
    (∑ x : X, (((V.filter fun j => j ∈ D.N x).card:ℝ))^2) ≤ R

theorem moment_weight {R : ℝ} (hm : Moment D R) (H : ℕ)
    {k : Key X I} (hk : k ∈ keys D) :
    (∑ x : X, Q D H k x ^ 2) ≤ (H:ℝ)^2*R := by
  simp_rw [Q_eq]
  refine Boundary.weighted (candidates D H k) univ (fun j => ((hits D k j).card:ℝ))
    (fun x j => j ∈ D.N x) (U := (H:ℝ)) (D := R) ?_ ?_
  · exact fun j hj => ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (mem_filter.mp hj).2.2⟩
  · apply le_trans _ (hm (candidates D H k) (candidates_le D H hk))
    apply le_of_eq
    apply sum_congr rfl
    intro x _
    congr 3
    ext j
    simp only [mem_filter]

omit [Fintype X] in
def Truncated (H : ℕ) (e : Edge X I) : Prop :=
  (hits D (e.v,e.wit false,e.c) (e.wit true)).card ≤ H

omit [Fintype X] in
theorem trunc_at {e : Edge X I} {H : ℕ} (hc : Truncated D H e) (a : Slot) :
    (hits D (key a e).1 (e.wit (!a.2))).card ≤ H := by
  rcases a with ⟨b,(_|_)⟩
  · exact hc
  · change (hits D (e.v,e.wit true,e.c) (e.wit false)).card ≤ H
    rw [hits_swap]
    exact hc

theorem hit_at {e : Edge X I} (he : Legal D e) (a : Slot) :
    e.z ∈ hits D (key a e).1 (e.wit (!a.2)) := by
  obtain ⟨hi,hc,_⟩ := on_short D (he.common a.2)
  exact mem_filter.mpr ⟨he.z,hi,(on_short D (he.common (!a.2))).1,hc⟩

theorem branch_at {e : Edge X I} {H : ℕ} (he : Legal D e) (hc : Truncated D H e)
    (a : Slot) : (e.wit (!a.2),e.z) ∈ branches D H (key a e).1 (key a e).2 := by
  have hz := hit_at D he a
  exact mem_choices.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨he.wit _,card_pos.mpr ⟨e.z,hz⟩,trunc_at D hc a⟩,
    (on_short D (he.through a.1 (!a.2))).1⟩,hz⟩

end Turaudit.Pairing
