module

public import Audit.BaseUnion

/-! The two uses of the sampling argument. A positive common-neighbour exponent buys failure in all orders; the endpoint uses one order. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Turaudit.Small Filter PowScale
open scoped Classical
variable {Ω W : Type*} [Fintype Ω] {n K R U p : ℕ} {hn : R0.Legal n}
    {G : SimpleGraph W} {x y : Ω → W} {A X : Finset W}
variable {P Y : Type*} [Fintype P] [Fintype Y] {I : P → Y → Prop}
variable {q : ℕ}

theorem simultaneous (e : Glue.Edge I) (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G)
    (hb : Budget R (Glue.avoidSize (Glue.small hn) I) p q U) (h : Glue.Incidences G x y R)
    (ha : univ.image y ⊆ A) (hp : A.card ≤ p)
    (hs : (univ.image x).card ≤ R) (hq : q ≤ Fintype.card Ω) :
    let b := Glue.avoidSize (Glue.small hn) I
    Fintype.card Ω^3 ≤ 2*(samples hn G (4*b) x y true).card := by
  intro b
  let K := 4*b
  let V := avail hn G K x
  let D := (univ : Finset (Tri Ω)).filter fun u => ¬Pick.clean x y (block hn G K) u
  let B := (univ : Finset (Tri Ω)).filter fun u => ¬proper hn G K x y u
  have hu : B ⊆ V ∪ D := by
    intro u he
    by_contra hh
    simp only [V,D,avail,mem_union,mem_filter,mem_univ,true_and,not_or,not_not] at hh
    exact (mem_filter.mp he).2 hh
  have hd : D.card ≤ 3*(Fintype.card Ω^2*Pick.fee R R K) :=
    Pick.dirty h hs (fun _ => Rect.stops_small _)
  have hc : factor*D.card ≤ Fintype.card Ω^3 := by
    have he : factor*(3*Pick.fee R R K) ≤ Fintype.card Ω := hb.clashes.trans hq
    linarith only [Nat.mul_le_mul_left factor hd,Nat.mul_le_mul_left (Fintype.card Ω^2) he]
  have hv : factor*V.card ≤ 2*Fintype.card Ω^3 := success e hf hb h ha hp hs hq
  apply all_orders
  change factor*B.card ≤ _
  have ht := Nat.mul_le_mul_left factor ((card_le_card hu).trans (card_union_le V D))
  linarith only [ht,hv,hc]

def Check (all : Bool) (R b p q : ℕ) := if all then ∃ U, Budget R b p q U
  else 8*b*R<q ∧ 96*Pick.fee R R (4*b) ≤ q

variable [Fintype W] {H : Reln W} {j : ℕ} {w : W} {all : Bool}

theorem Data.sample (h : Data G H j R) (e : Glue.Edge I)
    (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G)
    (hcheck : Check all R (Glue.avoidSize (Glue.small hn) I) (poolCap j R) q)
    (hq : q ≤ (menu H j w).card) :
    let S := menu H j w
    q^3 ≤ 32*(samples hn G (4*Glue.avoidSize (Glue.small hn) I) (Pick.x S) (Pick.y S) all).card := by
  intro S
  have ht : q ≤ Fintype.card ↥S := hq.trans_eq (Fintype.card_coe _).symm
  apply (Nat.pow_le_pow_left ht 3).trans
  cases all
  · obtain ⟨ha,hf'⟩ := show _ ∧ _ from hcheck
    exact first_order e hf (h.distribution w) (h.support w) (ha.trans_le ht) (hf'.trans ht)
  · obtain ⟨U,hu⟩ := show ∃ U, Budget _ _ _ _ U from hcheck
    exact (simultaneous e hf hu (h.distribution w) (bases _ _ _) (h.pool w)
      (h.support w) ht).trans (Nat.mul_le_mul_right _ (by decide : 2≤32))

end Turaudit.Subcritical
