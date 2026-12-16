module

public import Audit.ReadLinks
public import Audit.Incidence

/-! The incidence pattern H of §§8–9.
The types of positions, words, observations, and all indices are finite
and independent of the host. Shape and the leaf identifications are
supplied by the finite list of tests. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Wire
open Selector
open scoped Classical

inductive Frame where
  | A | B | C | D
  deriving DecidableEq

instance : Fintype Frame :=
  ⟨{.A,.B,.C,.D},by intro x; cases x <;> simp⟩

/-- Every leaf has two right variables. Each main leaf line may have a
root point on it. Each such point may belong to one line root. -/
structure Forest (X E P L : Type*) where
  first : E → X
  second : E → X
  root : E → Option P
  parent : P → Option L

def Rooted {X E P L : Type*} (t : Forest X E P L) :=
  (∀ x : P, ∃ e, t.root e = some x) ∧ ∀ l : L, ∃ x, t.parent x = some l

inductive Index (n : ℕ) (A X E : Type*) where
  | v
  | o
  | anchor
  | right (p : Base n A X)
  | leaf (e : E) (side : Bool)
  | priv (p : Pos n A X) (side : Bool)
  | colour (w : Word n A X) (j : Fin 4)
  | inner (u : Use n A X) (i : Fin 998) (side : Bool)
  | path (u : Use n A X) (i : Fin 999) (j : Fin 5)
  deriving Fintype

inductive Obs (n : ℕ) (A X E : Type*) where
  | leaf (e : E) (side : Bool)
  | explicit (p : Base n A X)
  | coord (u : Use n A X) (i : Fin 999) (side : Bool)
  | step (u : Use n A X) (i : Fin 999) (j : Fin 4)
  deriving Fintype

variable {n : ℕ} {A X E P L : Type*}

def mainFrame (D : Specs n A X) : Index n A X E → Frame
  | .v => .A
  | .o => .B
  | .anchor => .A
  | .right _ => .B
  | .leaf _ b | .priv _ b => if b then .C else .A
  | .colour w _ => if kind D w then .D else .C
  | .inner _ i _ => if (i.val+1)%2 = 0 then .A else .C
  | .path _ _ j => if j.val%2 = 0 then .B else .A

def takes (D : Specs n A X) (x : Index n A X E) (f : Frame) :=
  mainFrame D x = f ∨ (x=.v ∧ (f=.B ∨ f=.C)) ∨ (x=.o ∧ f=.D)

def atEnd (D : Specs n A X) (u : Use n A X) (b : Bool) :=
  if b then target D u else source D u

/-- The pair at step i of the auxiliary path. Its two coordinates are
the source and target sides, not two copies of the same position. -/
def state (D : Specs n A X) (u : Use n A X) (i : Fin 1000) (b : Bool) : Index n A X E :=
  if h : i.val = 0 then .priv (atEnd D u b) false
  else if h' : i.val = 999 then .priv (atEnd D u b) true
  else .inner u ⟨i.val-1,by omega⟩ b

def left (D : Specs n A X) (u : Use n A X) (i : Fin 999) (b : Bool) : Index n A X E :=
  if i.val%2=0 then state D u i.castSucc b else state D u i.succ b

def direction (D : Specs n A X) (u : Use n A X) (i : Fin 999) (b : Bool) : Index n A X E :=
  if i.val%2=0 then state D u i.succ b else state D u i.castSucc b

def pathA : Fin 4 → Fin 5 := ![1,1,3,3]
def pathB : Fin 4 → Fin 5 := ![0,2,2,4]

abbrev Triple (I : Type*) := I × I × I

def triple (D : Specs n A X) (t : Forest X E P L) :
    Obs n A X E → Triple (Index n A X E)
  | .leaf e false => (.leaf e false,.right (.inl (.var (t.first e))),.leaf e true)
  | .leaf e true  => (.anchor,.right (.inl (.var (t.second e))),.leaf e true)
  | .explicit p   => (.priv (expose p) false,.right p,.priv (expose p) true)
  | .coord u i b  => (left D u i b,.path u i (if b then 4 else 0),direction D u i b)
  | .step u i j   => (.path u i (pathA j),.path u i (pathB j),.colour (word u) j)

def mode (D : Specs n A X) : Obs n A X E → Bool
  | .step u _ _ => kind D (word u)
  | _ => false

def member {I : Type*} (x : I) (z : Triple I) := x=z.1 ∨ x=z.2.1 ∨ x=z.2.2

abbrev Point (n : ℕ) (A X E P : Type*) := Index n A X E ⊕ P
abbrev Line (n : ℕ) (A X E L : Type*) := Frame ⊕ Obs n A X E ⊕ L

def incidence (D : Specs n A X) (t : Forest X E P L) :
    Point n A X E P → Line n A X E L → Prop
  | .inl x,.inl f => takes D x f
  | .inl x,.inr (.inl o) => member x (triple D t o)
  | .inr y,.inr (.inl (.leaf e false)) => t.root e = some y
  | .inr y,.inr (.inr l) => t.parent y = some l
  | _,_ => False

def H (D : Specs n A X) (t : Forest X E P L) := Inc.graph (incidence D t)

end Turaudit.Wire
