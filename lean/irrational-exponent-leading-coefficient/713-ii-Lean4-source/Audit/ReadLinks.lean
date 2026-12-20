module

public import Audit.Links

/-! From one common affine/dilational action for each word to the
assertions of a single test, through the actual finite selector wiring.
Only explicitly attached positions are assumed nonzero. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Selector
open scoped Classical
variable {n : ℕ} {A X K : Type*} [Field K] {D : Specs n A X}
  {f : Pos n A X → K} {c : Word n A X → K}

def act (d : Bool) (c x : K) := if d then c*x else x+c
def measure (d : Bool) (x y : K) := if d then y/x else y-x

structure Reads (D : Specs n A X) (f : Pos n A X → K) (c : Word n A X → K) : Prop where
  explicit : ∀ p, f (expose p) ≠ 0
  applies : ∀ u, f (target D u) = act (kind D (word u)) (c (word u)) (f (source D u))

theorem Reads.nonzero (R : Reads D f c) : ∀ z, f z ≠ 0 := by
  rintro (p|p)
  · by_cases h : privateOnly p
    · let z : Hidden n A X := ⟨p,h⟩
      have he := R.applies (.inr z)
      change f (.inr z)=c (.inr z)*f (.inl p) at he
      intro h0
      apply R.explicit p
      rw [show expose p = Sum.inr z from exposed_hidden z,he,h0,mul_zero]
    exact (exposed_visible h) ▸ R.explicit p
  · rw [← exposed_hidden p]
    exact R.explicit p.val

theorem Reads.link_value (R : Reads D f c) (u : Use n A X) :
    measure (kind D (word u)) (f (source D u)) (f (target D u)) = c (word u) := by
  rw [R.applies]
  unfold act measure
  split
  · exact mul_div_cancel_right₀ _ (R.nonzero _)
  · exact add_sub_cancel_left _ _

theorem Reads.ends (R : Reads D f c) (j : Job A) :
    let r := wiring D j
    measure r.kind (f (actual r.x)) (f (actual r.y)) =
      measure r.kind (f (actual r.z)) (f (actual r.t)) := by
  let m := fun i => Selector.measure (wiring D j).kind
    (f (.inl (link D j i false))) (f (.inl (link D j i true)))
  have h : ∀ i : Fin 4, m i.castSucc = m i.succ := by
    intro i
    exact (R.link_value (.inl (j,i,false))).trans (R.link_value (.inl (j,i,true))).symm
  exact (h 0).trans ((h 1).trans ((h 2).trans (h 3)))

def Reads.value (R : Reads D f c) (p : Port n A X) : Kˣ :=
  Units.mk0 (f (actual p)) (R.nonzero _)

theorem Reads.satisfies (R : Reads D f c) : Satisfies D (FieldComp K) R.value := by
  intro j
  have hh := R.ends j
  dsimp only [measure] at hh
  dsimp only [FieldComp]
  split <;> next he => simp only [he,ite_true,ite_false,Bool.false_eq_true] at hh;exact hh

theorem Reads.sound (R : Reads D f c)
    (he : f (actual (.s 0)) ≠ f (actual (.s (Fin.last n)))) :
    ∃ i : Fin n, ∀ a, D.test a=i →
      let v := fun j => R.value (.var (D.arg a j))
      FieldComp K (D.kind a) (v 0) (v 1) (v 2) (v 3) := by
  have hn : R.value (.s 0) ≠ R.value (.s (Fin.last n)) := fun h => he (congrArg Units.val h)
  exact Selector.sound (decode R.satisfies hn)

end Turaudit.Selector
