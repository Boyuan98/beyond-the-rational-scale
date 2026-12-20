module

public import Audit.LoopStart
public import Audit.PairLoop
public import Audit.ColourProduct

/-! Seven roles are distinguished globally. The two different steps in
one pair still need separate within-role inequalities. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset Darts Colour
open scoped Classical
variable {X I : Type*} {n : ℕ}

def bases (E : Edge X I) : Option Bool → I
  | none => E.c
  | some b => E.base b

def which : Option Bool → Role
  | none => .third
  | some false => .first
  | some true => .second

theorem which_inj : Function.Injective which := by
  rintro (_|(_|_)) (_|(_|_)) <;> simp [which]

theorem other (b : Option Bool) : which b ≠ .witness := by
  rcases b with _|(_|_) <;> simp [which]

structure Paint (X I : Type*) where
  row : X → Option Bool
  col : I → Role

structure Painted (C : Paint X I) (E : Edge X I) : Prop where
  zr : C.row E.z=none
  rr : ∀ a b, C.row (E.row a b)=some a
  br : ∀ a, C.col (bases E a)=which a
  wr : ∀ b, C.col (E.wit b)=.witness
  pair : ∀ a, Function.Injective (E.row a)
  wit : Function.Injective E.wit

theorem row_mem (E : Edge X I) (a b : Bool) :
    E.row a b ∈ stateLabels (state a E) := by cases b <;> simp [stateLabels,state]

theorem from_row {E : Edge X I} {a : Bool} {x : X} (h : x ∈ stateLabels (state a E)) :
    ∃ b, x=E.row a b := by
  simp only [stateLabels,state,mem_insert,mem_singleton] at h
  rcases h with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem z_mem (E : Edge X I) : Sum.inl E.z ∈ edgeLabels E := by simp [edgeLabels]

theorem wit_mem (E : Edge X I) (b : Bool) : Sum.inr (E.wit b) ∈ edgeLabels E := by
  cases b <;> simp [edgeLabels]

theorem Painted.sep {C : Paint X I} {E : Edge X I} (h : Painted C E) : separated E := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,rfl⟩ := from_row hx
  obtain ⟨b,hx'⟩ := from_row hy
  have he := congrArg C.row hx'
  rw [h.rr,h.rr] at he
  cases he

/-- Only these incidences are needed for constructing the ordinary copy. -/
structure StepOn (N : X → Finset I) (E : Edge X I) : Prop where
  zc : E.c ∈ N E.z
  zw : ∀ b, E.wit b ∈ N E.z
  rb : ∀ a b, E.base a ∈ N (E.row a b)
  rw : ∀ a b, E.wit b ∈ N (E.row a b)

theorem Legal.on [Fintype X] {D : Board X I} {E : Edge X I} (h : Legal D E) :
    StepOn D.N E :=
  ⟨(on_short _ (h.common false)).2.1,fun b => (on_short _ (h.common b)).1,
    fun a b => (on_short _ (h.through a b)).2.1,fun a b => (on_short _ (h.through a b)).1⟩

abbrev Trip (S : Finset (Edge X I)) (E : Fin (n+1) → Edge X I) :=
  Chain table S E R0.side

variable {S : Finset (Edge X I)} {E : Fin (n+1) → Edge X I}

theorem follows (h : Trip S E) (hn : R0.Legal n) (i : Fin (n+1)) :
    (E i).base=(E (R0.after i)).base ∧ (E i).c=(E (R0.after i)).c ∧
    (E i).row (!R0.side i)=(E (R0.after i)).row (R0.side (R0.after i)) := by
  have hs : state (!R0.side i) (E i)=state (R0.side (R0.after i)) (E (R0.after i)) :=
    h.follow i
  rw [opposite hn] at hs ⊢
  exact (state_eq hs).2

theorem fixed (h : Trip S E) (hn : R0.Legal n) (i : Fin (n+1)) :
    bases (E i) = bases (E 0) := by
  apply constant_along (fun i => bases (E i)) _ i
  intro j
  funext a
  cases a
  · exact (follows h hn j).2.1
  · exact congrFun (follows h hn j).1 _

end Turaudit.Pairing
