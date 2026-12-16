module

public import Audit.TableCells

/-! The path indices are distinct in the ordinary host, even though both frame roles are represented using the same ambient vertex type. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Wire
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {s : UnitScale}
variable {T : Tables s G q} {j l x y a b z : W} {i r : Bool}

def vertices (x y : W) (p : Route W) : Fin 5 → W := ![x,p.2.1,p.1,p.2.2,y]

omit [Fintype W] in
theorem five {f : Fin 5 → W} (h₀₁ : f 0≠f 1) (h₀₂ : f 0≠f 2) (h₀₃ : f 0≠f 3)
    (h₀₄ : f 0≠f 4) (h₁₂ : f 1≠f 2) (h₁₃ : f 1≠f 3) (h₁₄ : f 1≠f 4)
    (h₂₃ : f 2≠f 3) (h₂₄ : f 2≠f 4) (h₃₄ : f 3≠f 4) : Function.Injective f := by
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all

theorem Tables.simple (hp : (z,a,b) ∈ (T.book i).roads T.X x y) (hne : x≠y) :
    Function.Injective (vertices x y (z,a,b)) := by
  have h := Latin.road.mp hp
  obtain ⟨ha,hx,_⟩ := Tables.roles h.start
  obtain ⟨hb,hy,_⟩ := Tables.roles h.stop
  have hz := Tables.right h.mid
  exact five (Tables.separate hx ha (by decide)) h.diff.symm (Tables.separate hx hb (by decide))
    hne (Tables.separate ha hz (by decide)) h.left (Tables.separate ha hy (by decide))
    (Tables.separate hz hb (by decide)) h.diff' (Tables.separate hb hy (by decide))

theorem Tables.word_role (hp : (z,a,b) ∈ (T.book i).roads T.X x y) (r : Fin 4) :
    (T.book i).word x y (z,a,b) r ∈ T.indices (side i) := by
  have h := Latin.road.mp hp
  fin_cases r
  · exact (Tables.roles h.start).2.2
  · exact (Tables.roles h.first).2.2
  · exact (Tables.roles h.last).2.2
  · exact (Tables.roles h.stop).2.2

end Turaudit.Boards
