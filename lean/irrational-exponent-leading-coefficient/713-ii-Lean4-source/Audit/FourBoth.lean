module

public import Audit.FourUnits

/-! Two disjoint proper tables on one frame. Both provide the required supply of internally simple, rainbow paths on the same large right domain. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {s : UnitScale}

omit [Fintype W] in
theorem Latin.expand {U : Latin W} {X Y : Finset W} (h : Y ⊆ X) (x y : W) :
    U.roads Y x y ⊆ U.roads X x y := by
  rintro ⟨z,a,b⟩ he
  have p := Latin.road.mp he
  exact Latin.road.mpr {p with mid := h p.mid}

structure Tables (s : UnitScale) (G : SimpleGraph W) (q : ℕ) where
  P : Pencil G q
  B : Fourth P
  X : Finset W
  both : Split B X (s.M 1 801)
  V : Finset W
  inside : V ⊆ X
  large : s.M 1 390 ≤ V.card
  roads : ∀ i x, x∈V → ∀ y, y∈V → s.M 3 0 ≤ ((both.table i).roads X x y).card

theorem Data.tables (h : Data s G q) : Nonempty (Tables s G q) := by
  obtain ⟨P,B,hb⟩ := h.four_axes
  obtain ⟨X,hx,⟨S⟩⟩ := h.split hb
  have hu (i : Bool) : (S.table i).left.card ≤ s.M 1 1006 :=
    (G.card_neighborFinset_eq_degree _).le.trans (h.upper _)
  obtain ⟨Y,hy,hy',h₁⟩ :=
    s.four 596 (hu false) (fun _ he => S.degree false he) hx
  obtain ⟨V,hv,hv',h₂⟩ :=
    s.four 390 (hu true) (fun _ he => S.degree true (hy he)) hy'
  refine ⟨⟨P,B,X,S,V,hv.trans hy,hv',?_⟩⟩
  intro i x fx y fy
  cases i
  · exact h₁ x (hv fx) y (hv fy)
  · exact (h₂ x fx y fy).trans (card_le_card (Latin.expand hy _ _))

end Turaudit.Boards
