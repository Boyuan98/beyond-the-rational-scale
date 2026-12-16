module

public import Audit.ListSteps

/-! A choice consistent for the entire field. No coherent assignment
is required. Numerical budgets are a convenient variant of those in §5.2. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Select
open Finset Local
open scoped Classical

def level (d u b : ℕ) : ℕ → ℕ
  | 0 => u+2
  | i+1 =>
    let B := level d u b i
    let cost := 1+d*(B+u+2)
    B+cost+max 1 cost*b

def budget (d u b : ℕ) := 1+d*level d u b d

theorem level_mono (d u b : ℕ) : Monotone (level d u b) :=
  monotone_nat_of_le_succ (by intro i;rw [level];omega)

variable {R E Ω : Type*} [Fintype R] [Nonempty R] [Field E] {d u b : ℕ}
  {Γ : Set (Ω → Prop)} {S : R → Finset E} {P : R → E → Ω → Prop}
  {T : Finset E} {mix : E → R → R → R}

theorem finite_selection
    (hS : ∀ x, (S x).card ≤ d) (hL : Lists Γ S P)
    (hT : d^4 < T.card) (hC : Computes Γ S P T mix u)
    (h : Cons Γ (budget d u b)) :
    ∃ c : R → E, (∀ y, c y ∈ S y) ∧ Cons (Γ ∪ Set.range (fun y => P y (c y))) b := by
  let B := level d u b
  let D := fun i x => options Γ S P (B i) x
  have hne : ∀ i, i ≤ d → ∀ x, (D i x).Nonempty := by
    intro i hi x
    have hl := old (hL x) (show 0 < 1 by decide)
    have hh : Cons Γ (1+Fintype.card (S x)*B i) := by
      rw [Fintype.card_coe]
      exact lower h (Nat.add_le_add_left (Nat.mul_le_mul (hS x) (level_mono d u b hi)) 1)
    obtain ⟨a,ha⟩ := choose_branch (fun z : S x => P x z.val) hl hh
    exact ⟨a.val,mem_filter.mpr ⟨a.property,ha⟩⟩
  have hmax : ∀ i, ∃ x, ∀ y, (D i y).card ≤ (D i x).card := by
    intro i
    obtain ⟨x,_,hx⟩ := exists_max_image univ (fun y => (D i y).card) univ_nonempty
    exact ⟨x,fun y => hx y (mem_univ _)⟩
  choose x hx using hmax
  let f := fun i => (D i (x i)).card
  have hmono : ∀ i, i < d → f (i+1) ≤ f i := by
    intro i _
    apply le_trans _ (hx i (x (i+1)))
    apply card_le_card
    intro a ha
    obtain ⟨hm,hc⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hm,lower hc (level_mono d u b (Nat.le_succ i))⟩
  have hf₀ : f 0 ≤ d := (card_filter_le _ _).trans (hS _)
  have hfd : 0 < f d := card_pos.mpr (hne d le_rfl _)
  obtain ⟨i,hi,he⟩ := plateau f hf₀ hfd hmono
  let X := x (i+1)
  let J := B i+u+2
  obtain ⟨a,ha⟩ := hne (i+1) hi X
  have hm : ∀ y, ∃! z, (a,z) ∈ pairs Γ S P J X y := by
    intro y
    refine partners _ (D (i+1) X) T (first_coords hL hS X y ?_) ?_ ?_ ha
    · unfold B
      rw [level]
      unfold J B
      omega
    · apply lt_of_le_of_lt _ hT
      have hd : (pairs Γ S P J X y).card ≤ d^2 := by
        apply (card_filter_le _ _).trans
        rw [card_product,sq]
        exact Nat.mul_le_mul (hS _) (hS _)
      exact (Nat.pow_le_pow_left hd 2).trans (by rw [← pow_mul])
    · intro t ht
      exact ⟨D i (mix t X y),project_options hC ht le_rfl,
        (hx i _).trans (le_of_eq he)⟩
  have hu : ∀ y, ∃ z, (a,z) ∈ pairs Γ S P J X y ∧
      ∀ z', (a,z') ∈ pairs Γ S P J X y → z'=z := hm
  choose c hc hc' using hu
  have hmem : ∀ y, c y ∈ S y :=
    fun y => (mem_product.mp (mem_filter.mp (hc y)).1).2
  have ha' := mem_filter.mp ha
  have hw : ∀ Z ∈ Set.range (fun y => P y (c y)),
      Witness (insert (P X a) Γ) (1+d*J) Z := by
    rintro _ ⟨y,rfl⟩
    exact unique_force hL hS ha'.1 (hc' y)
  have hcons : Cons (insert (P X a) Γ) (max 1 (1+d*J)*b) := by
    apply lower ha'.2
    unfold J B
    rw [level]
    omega
  have hout := adjoin_family hw hcons
  refine ⟨c,hmem,?_⟩
  intro W hW hcard
  exact hout W (hW.trans (Set.union_subset_union_left _ (Set.subset_insert _ _))) hcard

end Turaudit.Select
