module

public import Audit.TableHost

/-! Read a word on a real table. For fixed colours, equality in any one of the five index positions propagates through the entire path. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
abbrev Spell (W : Type*) := Fin 4 → W
abbrev Track (W : Type*) := Fin 5 → W

def endAt (b : Bool) : Fin 5 := if b then 4 else 0
def route {W : Type*} (p : Track W) : Route W := (p 2,p 1,p 3)

variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}

structure Reads (T : Tables s G q) (i : Bool) (w : Spell W) (p : Track W) : Prop where
  left : p 0 ∈ T.V
  right : p 4 ∈ T.V
  off : p 0≠p 4
  road : route p ∈ (T.book i).roads T.X (p 0) (p 4)
  name : (T.book i).word (p 0) (p 4) (route p)=w

theorem Reads.cell (h : Reads T i w p) (j : Fin 4) :
    (T.book i).edge (p (pathB j)) (p (pathA j)) ∧
      (T.book i).ink (p (pathB j)) (p (pathA j))=w j := by
  have hr := Latin.road.mp h.road
  refine ⟨?_,?_⟩
  · fin_cases j
    · exact hr.start
    · exact hr.first
    · exact hr.last
    · exact hr.stop
  · rw [← h.name]
    fin_cases j <;> rfl

theorem Reads.unique (h : Reads T i w p) (g : Reads T i w r) {j : Fin 5} (he : p j=r j) :
    p=r := by
  have ha (u : Fin 4) : p (pathA u)=r (pathA u) ↔ p (pathB u)=r (pathB u) := by
    obtain ⟨h₁,h₂⟩ := h.cell u
    obtain ⟨g₁,g₂⟩ := g.cell u
    constructor
    · intro h
      rw [h] at h₁ h₂
      exact (T.book i).col h₁ g₁ (h₂.trans g₂.symm)
    · intro h
      rw [h] at h₁ h₂
      exact (T.book i).row h₁ g₁ (h₂.trans g₂.symm)
  have h₁ : p 1=r 1 ↔ p 0=r 0 := ha 0
  have h₂ : p 1=r 1 ↔ p 2=r 2 := ha 1
  have h₃ : p 3=r 3 ↔ p 2=r 2 := ha 2
  have h₄ : p 3=r 3 ↔ p 4=r 4 := ha 3
  have h₀ : p 0=r 0 := by fin_cases j <;> change p _ = r _ at he <;> tauto
  funext j
  fin_cases j <;> first
    | exact h₀
    | exact h₁.mpr h₀
    | exact h₂.mp (h₁.mpr h₀)
    | exact h₃.mpr (h₂.mp (h₁.mpr h₀))
    | exact h₄.mp (h₃.mpr (h₂.mp (h₁.mpr h₀)))

end Turaudit.Transport
