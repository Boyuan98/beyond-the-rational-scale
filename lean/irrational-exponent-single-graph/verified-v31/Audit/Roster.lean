module

public import Audit.Adaptive

/-! A disjoint inventory of the actual vertex roles of H. Each use
has 998 internal pairs and 999 paths of five indices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Wire
open Selector Finset
open scoped Classical
variable {n : ℕ} {A X E P L Q M : Type*}

inductive Stable (n : ℕ) (A X E : Type*) where
  | v
  | o
  | anchor
  | right (p : Base n A X)
  | leaf (e : E) (b : Bool)
  | colour (w : Word n A X) (j : Fin 4)
  deriving Fintype

abbrev Piece := (Fin 998 × Bool) ⊕ (Fin 999 × Fin 5)
abbrev New (n : ℕ) (A X : Type*) := (Pos n A X × Bool) ⊕ (Use n A X × Piece)
abbrev All (n : ℕ) (A X E : Type*) := Stable n A X E ⊕ New n A X

def stable : Stable n A X E → Index n A X E
  | .v => .v
  | .o => .o
  | .anchor => .anchor
  | .right p => .right p
  | .leaf e b => .leaf e b
  | .colour w j => .colour w j

def part (u : Use n A X) : Piece → Index n A X E
  | .inl (i,b) => .inner u i b
  | .inr (i,j) => .path u i j

def put : All n A X E → Index n A X E
  | .inl s => stable s
  | .inr (.inl (p,b)) => .priv p b
  | .inr (.inr (u,z)) => part u z

def role : Index n A X E → All n A X E
  | .v => .inl .v
  | .o => .inl .o
  | .anchor => .inl .anchor
  | .right p => .inl (.right p)
  | .leaf e b => .inl (.leaf e b)
  | .colour w j => .inl (.colour w j)
  | .priv p b => .inr (.inl (p,b))
  | .inner u i b => .inr (.inr (u,.inl (i,b)))
  | .path u i j => .inr (.inr (u,.inr (i,j)))

def roster : Index n A X E ≃ All n A X E :=
  ⟨role,put,by intro i; cases i <;> rfl,by
    rintro (s|⟨p,b⟩|⟨u,⟨i,b⟩|⟨i,j⟩⟩)
    · cases s <;> rfl
    all_goals rfl⟩

theorem role_stable (s : Stable n A X E) : role (stable s) = .inl s := by
  cases s <;> rfl

theorem role_part (u : Use n A X) (z : Piece) :
    role (part (E:=E) u z) = .inr (.inr (u,z)) := by
  rcases z with ⟨i,b⟩|⟨i,j⟩ <;> rfl

theorem flex_iff (i : Index n A X E) : flexible i ↔ ∃ z, role i = Sum.inr z := by
  cases i <;> simp [flexible,role]

theorem piece_size : Fintype.card Piece = 6991 := by
  simp [Piece,Fintype.card_sum,Fintype.card_prod]

def load (S : Finset Q) (k : Stable n A X E → Q) (y : P → Q)
    [Fintype A] [Fintype X] [Fintype E] [Fintype P] : Finset Q :=
  S ∪ univ.image k ∪ univ.image y

variable [Fintype A] [Fintype X] [Fintype E] [Fintype P] [Fintype L]

abbrev Vertices (n : ℕ) (A X E P L : Type*) := Point n A X E P ⊕ Line n A X E L

theorem space (S : Finset Q) (k : Stable n A X E → Q) (y : P → Q)
    (h : S.card ≤ Fintype.card L) :
    (load S k y).card + Fintype.card (Pos n A X)*2 +
      Fintype.card (Use n A X)*Fintype.card Piece ≤ Fintype.card (Vertices n A X E P L) := by
  have h₁ : (load S k y).card ≤ S.card + Fintype.card (Stable n A X E) + Fintype.card P := by
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le.trans (by rw [card_univ])) _))
      (card_image_le.trans (by rw [card_univ])))
  simp only [Vertices,Point,Line,Fintype.card_sum,Fintype.card_congr
    (roster (n:=n) (A:=A) (X:=X) (E:=E)),All,New,Fintype.card_prod,Fintype.card_bool]
  omega

end Turaudit.Wire
