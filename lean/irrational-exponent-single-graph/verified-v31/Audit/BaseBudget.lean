module

public import Audit.BaseSuccess

/-! A finite numerical test for a simultaneous failure in every ordering. The power comparison is an integer inequality. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Pairing Filter PowScale
open scoped Classical
variable {Ω W : Type*} [Fintype Ω] {n K R U p : ℕ} {hn : R0.Legal n}
    {G : SimpleGraph W} {x y : Ω → W} {A X : Finset W}
variable {P Y : Type*} [Fintype P] [Fintype Y] {I : P → Y → Prop}
variable {q : ℕ}

def factor := 6*Small.orders.card

structure Budget (R b p q U : ℕ) : Prop where
  pos : 0<U
  high : 2*b≤U
  sparse : factor*(R*U)≤q
  rich : (factor*R^3)^3*Pairs.fee b R U p R (R^2) ≤ q^9*U
  clashes : factor*(3*Pick.fee R R (4*b))≤q

theorem cube {a b c : ℕ} (h : a^3*c ≤ b^9*c) (hc : 0<c) : a ≤ b^3 := by
  have he := Nat.le_of_mul_le_mul_right h hc
  by_contra! hn
  have ht := Nat.pow_lt_pow_left hn (by decide : (3:ℕ)≠0)
  rw [← pow_mul] at ht
  exact (not_lt_of_ge he) ht

theorem success (e : Glue.Edge I) (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G)
    (hb : Budget R (Glue.avoidSize (Glue.small hn) I) p q U) (h : Glue.Incidences G x y R)
    (ha : univ.image y ⊆ A) (hp : A.card ≤ p)
    (hs : (univ.image x).card ≤ R) (hq : q ≤ Fintype.card Ω) :
    let b := Glue.avoidSize (Glue.small hn) I
    factor*(avail hn G (4*b) x).card ≤ 2*Fintype.card Ω^3 := by
  intro b
  let B := candidate hn G (4*b) U A (univ.image x)
  have he : factor*(B.card*R^3) ≤ q^3 := by
    rw [mul_comm B.card,← mul_assoc]
    apply cube _ hb.pos
    rw [mul_pow,mul_assoc]
    exact (Nat.mul_le_mul_left _ (candidates e hf hb.high hp hs)).trans hb.rich
  apply (Nat.mul_le_mul_left factor (avail_count h ha hs hn (4*b) U)).trans
  rw [mul_add,← mul_assoc,two_mul]
  apply Nat.add_le_add _ (he.trans (Nat.pow_le_pow_left hq 3))
  rw [pow_succ' _ 2]
  exact Nat.mul_le_mul_right _ (hb.sparse.trans hq)

end Turaudit.Subcritical
