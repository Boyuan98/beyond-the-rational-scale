module

public import Audit.WireShape

/-! §11.1 with n+1=L even, n≥3. The point indexed by z i in the code
is z_(i+1) in the manuscript. false indexes the x-row and true the y-row.
Only the last transversal in the x-row is absent. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.R0
open scoped Classical
variable {n : ℕ}

inductive Pt (n : ℕ) where
  | row (b : Bool) (i : Fin (n+1))
  | z (i : Fin (n+1))
  deriving Fintype, DecidableEq

abbrev Link (n : ℕ) := {a : Bool × Fin (n+1) // a.1 = true ∨ a.2 ≠ Fin.last n}

inductive Ln (n : ℕ) where
  | base (f : Option Bool)
  | cross (j : Link n)
  deriving Fintype

def Legal (n : ℕ) := 3 ≤ n ∧ n%2 = 1

def side (i : Fin (n+1)) : Bool := decide (i.val%2=1)

def after (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val<n then ⟨i.val+1,by omega⟩ else 0

def covers (i j : Fin (n+1)) := j=i ∨ j=after i

def inc : Pt n → Ln n → Prop
  | .row _ i, .base f => some (side i)=f
  | .z _, .base f => none=f
  | .row b i, .cross j => b=j.val.1 ∧ covers j.val.2 i
  | .z i, .cross j => i=j.val.2

def tag : Fin 3 → Pt n := ![.row false 0,.row false (Fin.last n),.z (Fin.last n)]
def link (b : Bool) (i : Fin n) : Link n :=
  ⟨(b,i.castSucc),Or.inr (by intro h;have := congrArg Fin.val h; simp at this; omega)⟩
def full (i : Fin (n+1)) : Link n := ⟨(true,i),Or.inl rfl⟩

theorem last_after : after (Fin.last n) = 0 := by simp [after]

theorem after_succ (i : Fin n) : after i.castSucc = i.succ := by
  apply Fin.ext
  simp [after,i.isLt]

theorem alt (hn : Legal n) (i : Fin (n+1)) : side i ≠ side (after i) := by
  have := hn.2
  unfold after
  split <;> simp [side] <;> omega

theorem after_ne (hn : Legal n) (i : Fin (n+1)) : i ≠ after i :=
  fun h => alt hn i (congrArg side h)

theorem after_twice (hn : Legal n) (i j : Fin (n+1)) (h : i=after j) :
    j ≠ after i := by
  have := hn.1
  intro e
  have hi := congrArg Fin.val h
  have hj := congrArg Fin.val e
  unfold after at hi hj
  split at hi <;> split at hj <;> simp only [Fin.val_zero] at hi hj <;> omega

theorem link_ne (hn : Legal n) {i j k : Fin (n+1)} (h : i ≠ j)
    (hi : covers k i) (hj : covers k j) : side i ≠ side j := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact False.elim (h rfl)
  · exact alt hn _
  · exact (alt hn _).symm
  · exact False.elim (h rfl)

theorem link_unique (hn : Legal n) {i j k l : Fin (n+1)} (h : i ≠ j)
    (hi : covers k i) (hj : covers k j) (hi' : covers l i) (hj' : covers l j) : k=l := by
  unfold covers at *
  have h1 := after_twice hn k l
  have h2 := after_twice hn l k
  grind

theorem linear (hn : Legal n) : Inc.Linear (inc (n:=n)) := by
  rintro (⟨b,i⟩|i) (⟨c,j⟩|j) (f|u) (g|w) ne h₁ h₂ h₃ h₄
  all_goals simp only [inc,ne_eq,Pt.row.injEq,Pt.z.injEq] at *
  · exact congrArg Ln.base (h₁.symm.trans h₃)
  · exact False.elim (link_ne hn (fun h => ne ⟨h₃.1.trans h₄.1.symm,h⟩) h₃.2 h₄.2
      (Option.some.inj (h₁.trans h₂.symm)))
  · exact False.elim (link_ne hn (fun h => ne ⟨h₁.1.trans h₂.1.symm,h⟩) h₁.2 h₂.2
      (Option.some.inj (h₃.trans h₄.symm)))
  · exact congrArg Ln.cross (Subtype.ext (Prod.ext (h₁.1.symm.trans h₃.1)
      (link_unique hn (fun h => ne ⟨h₁.1.trans h₂.1.symm,h⟩) h₁.2 h₂.2 h₃.2 h₄.2)))
  all_goals grind

theorem tagged (hn : Legal n) {i j : Fin 3} {l : Ln n}
    (h : inc (tag i) l) (h' : inc (tag j) l) : i=j := by
  have h0 := hn.1
  have h1 := hn.2
  have he : (0:Fin (n+1)) ≠ Fin.last n := by
    intro e
    have := congrArg Fin.val e
    simp at this
    omega
  have hs : side (0:Fin (n+1)) ≠ side (Fin.last n) := by simp [side,h1]
  have hf : after (0:Fin (n+1)) ≠ Fin.last n := by
    intro e
    have := congrArg Fin.val e
    simp [after,show 0<n by omega] at this
    omega
  cases l with
  | base f => fin_cases i <;> fin_cases j <;> simp [tag,inc] at h h' ⊢ <;> grind
  | cross a =>
    have prop := a.property
    have hz : ∀ k : Fin (n+1), after k=0 → k=Fin.last n := by
      intro k e
      have := congrArg Fin.val e
      unfold after at this
      split at this <;> simp at this
      apply Fin.ext
      simp
      omega
    fin_cases i <;> fin_cases j <;> simp [tag,inc,covers] at h h' ⊢ <;> grind

def baseOf : Pt n → Ln n
  | .row _ i => .base (some (side i))
  | .z _ => .base none

theorem onBase (p : Pt n) : inc p (baseOf p) := by
  cases p <;> rfl

theorem tag_injective (hn : Legal n) : Function.Injective (tag (n:=n)) := by
  intro i j h
  exact tagged hn (onBase (tag i)) (by rw [← h]; exact onBase _)

theorem terminal_base (hn : Legal n) (i : Fin 3) :
    ∃ j : Link n, inc (tag i) (.cross j) := by
  have h0 := hn.1
  fin_cases i
  · exact ⟨link false ⟨0,by omega⟩,rfl,Or.inl rfl⟩
  · let a : Fin n := ⟨n-1,by omega⟩
    refine ⟨link false a,rfl,Or.inr ?_⟩
    change Fin.last n=after a.castSucc
    rw [after_succ]
    apply Fin.ext
    simp [a]; omega
  · exact ⟨full (Fin.last n),rfl⟩

end Turaudit.R0
