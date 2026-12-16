module

public import Audit.BaseOrders

/-! Union bound over all injective orders, with a single-order variant using the direct neighbour rule. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Turaudit.Small Filter PowScale
open scoped Classical
variable {Ω W : Type*} [Fintype Ω] {n K R U p : ℕ} {hn : R0.Legal n}
    {G : SimpleGraph W} {x y : Ω → W} {A X : Finset W}
variable {P Y : Type*} [Fintype P] [Fintype Y] {I : P → Y → Prop}

theorem all_orders (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (x y : Ω → W)
    (h : factor*((univ : Finset (Tri Ω)).filter fun u => ¬proper hn G K x y u).card ≤
      3*Fintype.card Ω^3) :
    Fintype.card Ω^3 ≤ 2*(samples hn G K x y true).card := by
  let B := (univ : Finset (Tri Ω)).filter fun u => ¬proper hn G K x y u
  let E := fun τ => (univ : Finset (Tri Ω)).filter fun u => ¬proper hn G K x y (turn3 τ u)
  let S := samples hn G K x y true
  have hu : univ ⊆ S ∪ orders.biUnion E := by
    intro u _
    by_cases he : u ∈ S
    · exact mem_union_left _ he
    · apply mem_union_right
      rw [show S=samples hn G K x y true from rfl,at_sample] at he
      push Not at he
      obtain ⟨τ,ht,hp⟩ := he
      exact mem_biUnion.mpr ⟨τ,ht,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  have h₁ := (card_le_card hu).trans (card_union_le _ _)
  have h₂ : (orders.biUnion E).card ≤ orders.card*B.card := by
    apply card_biUnion_le.trans
    apply sum_le_card_nsmul
    intro τ ht
    apply card_le_card_of_injOn (turn3 τ) _ (turn_inj (mem_orders.mp ht)).injOn
    exact fun _ he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  have ha : (univ : Finset (Tri Ω)).card=Fintype.card Ω^3 := by simp [Tri,pow_succ,mul_assoc]
  rw [ha] at h₁
  change 6*orders.card*B.card ≤ _ at h
  change _ ≤ 2*S.card
  linarith only [h,h₁,h₂]

theorem first_order (e : Glue.Edge I) (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G)
    (h : Glue.Incidences G x y R) (hs : (univ.image x).card ≤ R)
    (ha : 8*Glue.avoidSize (Glue.small hn) I*R < Fintype.card Ω)
    (hl : 96*Pick.fee R R (4*Glue.avoidSize (Glue.small hn) I) ≤ Fintype.card Ω) :
    Fintype.card Ω^3 ≤ 32*(samples hn G (4*Glue.avoidSize (Glue.small hn) I) x y false).card := by
  let K := 4*Glue.avoidSize (Glue.small hn) I
  have hk (u : Tri W) : (block hn G K u).card ≤ K := Rect.stops_small _
  apply (Pick.good h hs hk hl _ (Glue.neighbour_rule e h hf ha)).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro u hu
  obtain ⟨ht,hc⟩ := mem_filter.mp hu
  apply at_sample.mpr
  intro τ hτ
  have he : τ=id := by simpa [ordersFor] using hτ
  subst τ
  exact ⟨(mem_filter.mp ht).2,hc⟩

end Turaudit.Subcritical
