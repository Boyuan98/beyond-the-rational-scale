module

public import Audit.FreedomCosts

/-! Reindex a tuple after adjoining the newest block of independent coordinates. All old blocks, and the shared coefficient indices, stay disjoint. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Freedom
open Finset
open scoped Classical
variable {D A K : Type} {n : ℕ}

def peel : (Fin (n+1) × D) ⊕ A → D ⊕ ((Fin n × D) ⊕ A)
  | .inl (i,d) => Fin.cases (.inl d) (fun j => .inr (.inl (j,d))) i
  | .inr a => .inr (.inr a)

def restore : D ⊕ ((Fin n × D) ⊕ A) → (Fin (n+1) × D) ⊕ A
  | .inl d => .inl (0,d)
  | .inr (.inl (j,d)) => .inl (j.succ,d)
  | .inr (.inr a) => .inr a

theorem peel_injective : Function.Injective (peel (n:=n) (D:=D) (A:=A)) := by
  have h : Function.LeftInverse restore (peel (n:=n) (D:=D) (A:=A)) := by
    rintro (⟨i,d⟩|a)
    · cases i using Fin.cases <;> simp [peel,restore]
    rfl
  exact h.injective

theorem prepend {F : Type} [Field K] [Field F] [Algebra F K]
    {a : A → K} {x : D → K} {y : Fin n → D → K}
    (h : AlgebraicIndependent F (Sum.elim x (Sum.elim (Function.uncurry y) a))) :
    AlgebraicIndependent F (Sum.elim (Function.uncurry (Fin.cons x y : Fin (n+1) → D → K)) a) := by
  have he : Sum.elim (Function.uncurry (Fin.cons x y : Fin (n+1) → D → K)) a =
      Sum.elim x (Sum.elim (Function.uncurry y) a) ∘ peel := by
    funext u
    rcases u with ⟨i,d⟩|a
    · cases i using Fin.cases <;> simp [peel]
    rfl
  exact he.symm ▸ (h.comp peel peel_injective)

end Turaudit.Freedom
