module

public import Audit.PortSyntax

/-! Finite positions, words and their uses. Each comparison is a
four-link chain. There are two uses of a link word; a nonzero-test
word has just one use and ends at a fresh explicit position. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Selector
open scoped Classical
variable {n : ℕ} {A X : Type*}

abbrev Base (n : ℕ) (A X : Type*) := Port n A X ⊕ (Job A × Fin 3 × Bool)

def privateOnly : Base n A X → Prop
  | .inl .h => False
  | .inl (.var _) => False
  | .inl (.s i) => i.val ≠ 0 ∧ i.val ≠ n
  | _ => True

abbrev Hidden (n : ℕ) (A X : Type*) := {p : Base n A X // privateOnly p}
abbrev Pos (n : ℕ) (A X : Type*) := Base n A X ⊕ Hidden n A X
abbrev Word (n : ℕ) (A X : Type*) := (Job A × Fin 4) ⊕ Hidden n A X
abbrev Use (n : ℕ) (A X : Type*) := (Job A × Fin 4 × Bool) ⊕ Hidden n A X

/-- For each base port, exactly one explicit position: itself if visible,
the additional target of its single nonzero test if hidden. -/
def expose (p : Base n A X) : Pos n A X :=
  if hp : privateOnly p then .inr ⟨p,hp⟩ else .inl p

def forget : Pos n A X → Base n A X
  | .inl p => p
  | .inr p => p.val

theorem expose_injective : Function.Injective (expose (n:=n) (A:=A) (X:=X)) := by
  have h : Function.LeftInverse forget (expose (n:=n) (A:=A) (X:=X)) := by
    intro p;unfold expose;split <;> rfl
  exact h.injective

theorem exposed_hidden (p : Hidden n A X) : expose p.val = Sum.inr p := by
  rw [expose,dite_eq_left p.property]

theorem exposed_visible {p : Base n A X} (h : ¬ privateOnly p) : expose p = Sum.inl p := by
  rw [expose,dite_eq_right h]

def actual (p : Port n A X) : Pos n A X := .inl (.inl p)

def link (D : Specs n A X) (j : Job A) : Fin 5 → Bool → Base n A X :=
  let r := wiring D j
  ![fun b => .inl (if b then r.y else r.x),
    fun b => .inr (j,0,b),fun b => .inr (j,1,b),fun b => .inr (j,2,b),
    fun b => .inl (if b then r.t else r.z)]

def word : Use n A X → Word n A X
  | .inl (j,i,_) => .inl (j,i)
  | .inr p => .inr p

def kind (D : Specs n A X) : Word n A X → Bool
  | .inl (j,_) => (wiring D j).kind
  | .inr _ => true

def source (D : Specs n A X) : Use n A X → Pos n A X
  | .inl (j,i,b) => .inl (link D j (if b then i.succ else i.castSucc) false)
  | .inr p => .inl p.val

def target (D : Specs n A X) : Use n A X → Pos n A X
  | .inl (j,i,b) => .inl (link D j (if b then i.succ else i.castSucc) true)
  | .inr p => .inr p

theorem link_distinct (D : Specs n A X) (j : Job A) (i : Fin 5) :
    link D j i false ≠ link D j i true := by
  obtain ⟨h,h'⟩ := wiring_distinct D j
  fin_cases i <;> simp [link,h,h']

/-- Distinct as syntactic positions. Equal host values do not identify them. -/
theorem distinct_uses (D : Specs n A X) (u : Use n A X) :
    source D u ≠ target D u := by
  rcases u with ⟨j,i,b⟩|p
  · exact fun e => link_distinct D j _ (Sum.inl.inj e)
  · exact Sum.inl_ne_inr

variable [Fintype A] [Fintype X]

theorem use_count :
    Fintype.card (Use n A X) = 8 * Fintype.card (Job A) + Fintype.card (Hidden n A X) := by
  simp [Use,Fintype.card_sum,Fintype.card_prod];ring

theorem word_count :
    Fintype.card (Word n A X) = 4 * Fintype.card (Job A) + Fintype.card (Hidden n A X) := by
  simp [Word,Fintype.card_sum,Fintype.card_prod];ring

theorem job_count : Fintype.card (Job A) = 28 * Fintype.card A := by
  let e : Job A ≃ A × (Fin 4 ⊕ (Fin 4 × Fin 6)) :=
    { toFun := fun j => match j with
        | .rep a i => (a,.inl i)
        | .gate a i k => (a,.inr (i,k))
      invFun := fun j => match j with
        | (a,.inl i) => .rep a i
        | (a,.inr (i,k)) => .gate a i k
      left_inv := by intro j;cases j <;> rfl
      right_inv := by rintro ⟨a,i|⟨i,j⟩⟩ <;> rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_sum,Fintype.card_prod]
  ring

end Turaudit.Selector
