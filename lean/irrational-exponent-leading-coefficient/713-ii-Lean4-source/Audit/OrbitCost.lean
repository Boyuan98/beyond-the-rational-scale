module

public import Audit.OrbitEquations

/-! A single numerical form of the interpolation argument. Independent output parameters and all independent orbit conditions must fit within the available generators. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.OrbitRows
open Finset Level Freedom
open scoped Classical
variable {F K H T : Type} [Field F] [Field K] [Algebra F K] [CharZero K]
    {k n : ℕ} [NeZero k] [Fintype H] [Fintype T]

theorem saves (s : Finset K) (x : H → Level.Blocks k K) (hx : ∀ j, Known (span F s) (x j))
    (hd : Apart x) (a : Param k n → K) (hn : Fintype.card H * k≤n)
    (ha : ∀ j i, energy a (x j) i ∈ span F s) :
    ∃ m, m+117*Fintype.card H=Fintype.card (Param k n) ∧
      Cost F s m (Set.range a) := by
  have h := fun i => constrain s x hx hd a hn i (fun j => ha j i)
  have hc := (h 0).1
  have he := rectangle (x:=fun i w => a (i,w)) fun i => (h i).2
  refine ⟨_,?_,he⟩
  unfold Param
  rw [Fintype.card_prod,Fintype.card_fin,←Nat.mul_add,Nat.sub_add_cancel hc]

theorem necessity (s : Finset K) (x : H → Level.Blocks k K) (hx : ∀ j, Known (span F s) (x j))
    (hd : Apart x) (a : Param k n → K) (hn : Fintype.card H * k≤n)
    (ha : ∀ j i, energy a (x j) i ∈ span F s)
    (y : T → K) (hy : ∀ i, y i∈span F s)
    (hi : AlgebraicIndependent F (Sum.elim y a)) :
    Fintype.card T + 117*Fintype.card H ≤ s.card := by
  obtain ⟨m,hm,he⟩ := saves s x hx hd a hn ha
  have ht : Cost F s m (Set.range (Sum.elim y a)) := by
    apply he.recover
    intro t hs h
    rintro _ ⟨i,rfl⟩
    rcases i with i|i
    · exact mono F hs (hy i)
    exact h ⟨i,rfl⟩
  have hu := ht.upper hi
  rw [Fintype.card_sum] at hu
  omega

theorem capacity (s : Finset K) (x : H → Level.Blocks k K) (hx : ∀ j, Known (span F s) (x j))
    (hd : Apart x) (a : Param k n → K) (hn : Fintype.card H * k≤n)
    (ha : ∀ j i, energy a (x j) i ∈ span F s) (hi : AlgebraicIndependent F a) :
    117*Fintype.card H≤s.card := by
  obtain ⟨m,hm,he⟩ := saves s x hx hd a hn ha
  have hu := he.upper hi
  omega

end Turaudit.OrbitRows
