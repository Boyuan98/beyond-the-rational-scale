module

public import Audit.HostSelector
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

/-! Exact selector wiring. The finite types and endpoint maps below
are fixed before any field, value assignment or host is chosen.
Four comparison chains per assertion and six per argument place. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Selector
open scoped Classical

inductive Port (n : ℕ) (A X : Type*) where
  | h
  | s (i : Fin (n+1))
  | var (x : X)
  | arg (a : A) (i : Fin 4)
  | rep (a : A) (i : Fin 6)
  | slot (a : A) (i : Fin 4) (j : Fin 6)
  deriving Fintype

inductive Job (A : Type*) where
  | rep (a : A) (i : Fin 4)
  | gate (a : A) (i : Fin 4) (j : Fin 6)
  deriving Fintype

structure Row (P : Type*) where
  kind : Bool
  x : P
  y : P
  z : P
  t : P

variable {n : ℕ} {A X V : Type*}

def wiring (D : Specs n A X) : Job A → Row (Port n A X)
  | .rep a i =>
    let d := D.kind a
    ![⟨d,.arg a 0,.rep a 2,.rep a 0,.rep a 3⟩,
      ⟨d,.arg a 1,.rep a 2,.rep a 1,.rep a 3⟩,
      ⟨d,.arg a 2,.rep a 4,.rep a 0,.rep a 5⟩,
      ⟨d,.arg a 3,.rep a 4,.rep a 1,.rep a 5⟩] i
  | .gate a i j =>
    let x := Port.var (n:=n) (A:=A) (D.arg a i)
    let y := Port.arg (n:=n) (X:=X) a i
    let s := Port.s (A:=A) (X:=X) (D.test a).castSucc
    let t := Port.s (A:=A) (X:=X) (D.test a).succ
    let p := Port.slot (n:=n) (X:=X) a i
    ![⟨false,x,p 0,.h,s⟩,⟨false,x,p 1,.h,t⟩,
      ⟨false,y,p 2,.h,s⟩,⟨false,y,p 3,.h,t⟩,
      ⟨true,p 2,p 4,p 3,p 5⟩,⟨true,p 0,p 4,p 1,p 5⟩] j

theorem wiring_distinct (D : Specs n A X) (j : Job A) :
    (wiring D j).x ≠ (wiring D j).y ∧ (wiring D j).z ≠ (wiring D j).t := by
  cases j with
  | rep a i => fin_cases i <;> simp [wiring]
  | gate a i j => fin_cases j <;> simp [wiring]

def Satisfies (D : Specs n A X) (C : Comp V) (f : Port n A X → V) :=
  ∀ j, let r := wiring D j
       C r.kind (f r.x) (f r.y) (f r.z) (f r.t)

theorem compile {D : Specs n A X} {C : Comp V} {h : V} {s : ℕ → V}
    {x : X → V} {y : A → Fin 4 → V} (H : Network D C h s x y) :
    ∃ f : Port n A X → V, Satisfies D C f ∧ f .h = h ∧
      (∀ i, f (.s i) = s i.val) ∧ (∀ v, f (.var v) = x v) ∧
      ∀ a i, f (.arg a i) = y a i := by
  have hr := H.comparisons
  unfold Rep at hr
  choose r t z w z' w' h₁ h₂ h₃ h₄ using hr
  have hg := H.gates
  unfold J at hg
  choose p p' e e' b b' g₁ g₂ g₃ g₄ g₅ g₆ using hg
  let f : Port n A X → V
    | .h => h
    | .s i => s i.val
    | .var v => x v
    | .arg a i => y a i
    | .rep a j => ![r a,t a,z a,w a,z' a,w' a] j
    | .slot a i j => ![p a i,p' a i,e a i,e' a i,b a i,b' a i] j
  refine ⟨f,?_,rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  intro u
  cases u with
  | rep a i =>
    fin_cases i
    · exact h₁ a
    · exact h₂ a
    · exact h₃ a
    · exact h₄ a
  | gate a i j =>
    fin_cases j
    · exact g₁ a i
    · exact g₂ a i
    · exact g₃ a i
    · exact g₄ a i
    · exact g₅ a i
    · exact g₆ a i

def extend_s (f : Port n A X → V) (i : ℕ) :=
  if hi : i < n+1 then f (.s ⟨i,hi⟩) else f .h

theorem decode {D : Specs n A X} {C : Comp V} {f : Port n A X → V}
    (hs : Satisfies D C f) (he : f (.s 0) ≠ f (.s (Fin.last n))) :
    Network D C (f .h) (extend_s f) (fun x => f (.var x)) (fun a i => f (.arg a i)) := by
  constructor
  · rw [extend_s,extend_s,dite_eq_left (Nat.zero_lt_succ _),dite_eq_left (Nat.lt_succ_self _)]
    exact he
  · intro a
    exact ⟨f (.rep a 0),f (.rep a 1),f (.rep a 2),f (.rep a 3),f (.rep a 4),f (.rep a 5),
      hs (.rep a 0),hs (.rep a 1),hs (.rep a 2),hs (.rep a 3)⟩
  · intro a i
    have hz := (D.test a).isLt
    rw [extend_s,extend_s,dite_eq_left (by omega),dite_eq_left (by omega)]
    exact ⟨f (.slot a i 0),f (.slot a i 1),f (.slot a i 2),f (.slot a i 3),
      f (.slot a i 4),f (.slot a i 5),hs (.gate a i 0),hs (.gate a i 1),
      hs (.gate a i 2),hs (.gate a i 3),hs (.gate a i 4),hs (.gate a i 5)⟩

end Turaudit.Selector
