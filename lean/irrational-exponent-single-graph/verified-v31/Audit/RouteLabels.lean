module

public import Audit.RouteFinish

/-! Total labels on all ordered pairs, including equal entries, with a uniform finite label type. A collision supplies one common representative with two intersections, exactly the hypothesis Known. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Routing
open Selector Finset Transport Matching Boards Real Filter
open scoped Classical
variable {V : Type*} {A Z S : Finset V} {E F Y : Finset (V × V)} {N θ : ℝ}
    {C : Comp V} {i : Bool} {D : Finset (Finset (V × V))} {U : Bool → V → V} {T : V → V}
    {x y z : V}
variable {L : Type*}
variable {P : Bool → Labels.Partial V L}
variable {B : Finset V}

abbrev Names (N : ℝ) := Fin ⌊labelSize N⌋₊

theorem Large.name_bound (h : Large N) :
    2*(Fintype.card (Palette N):ℝ)^2 ≤ labelSize N*finalSize N := by
  have hh : 18*(coverSize N fullCut)^2 < labelSize N*finalSize N := by
    unfold coverSize labelSize finalSize
    rw [← rpow_mul_natCast h.pos.le,← rpow_add h.pos]
    exact h.gain (by norm_num) (by norm_num [epsilon,fullCut])
  linarith only [hh,pow_le_pow_left₀ (Nat.cast_nonneg _) h.palette 2]

theorem Large.name_count (h : Large N) {a b : ℕ} (hb : finalSize N ≤ (b:ℝ))
    (ha : a*b ≤ 2*Fintype.card (Palette N)^2) : a ≤ Fintype.card (Names N) := by
  have hc : (a:ℝ)*b ≤ 2*(Fintype.card (Palette N):ℝ)^2 := by exact_mod_cast ha
  have hp : 0<finalSize N := rpow_pos_of_pos h.pos _
  rw [Fintype.card_fin]
  exact Nat.le_floor ((mul_le_mul_iff_left₀ hp).mp
    ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg a)).trans (hc.trans h.name_bound)))

def Meaning (R : Routes (↥B) V L C) {Y : Type*} (f : Bool → (↥B × ↥B) → Y) :=
  ∀ i, ∀ g : Fin 4 → ↥B, f i (g 0,g 1) = f i (g 2,g 3) → Known R i g

theorem Large.labelling (h : Large N) (hb : finalSize N ≤ (B.card:ℝ))
    (R : Routes (↥B) V (Palette N) C) :
    ∃ f : Bool → (↥B × ↥B) → Names N, Meaning R f := by
  have hp : 0<B.card := by exact_mod_cast (show 0<finalSize N from rpow_pos_of_pos h.pos _).trans_le hb
  let : Nonempty (↥B) := (card_pos.mp hp).to_subtype
  have hf (i : Bool) : ∃ f : (↥B × ↥B) → Names N, ∀ g : Fin 4 → ↥B,
      f (g 0,g 1) = f (g 2,g 3) → Known R i g := by
    obtain ⟨S,hs,f,he⟩ := Labels.labels (R.K i) (R.marks i)
    rw [Fintype.card_coe] at hs
    obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α:=↥S) (β:=Names N)
      (by rw [Fintype.card_coe];exact h.name_count hb hs)
    exact ⟨a ∘ f,fun g hg => he _ _ (a.injective hg)⟩
  choose f hf using hf
  exact ⟨f,hf⟩

end Turaudit.Routing
