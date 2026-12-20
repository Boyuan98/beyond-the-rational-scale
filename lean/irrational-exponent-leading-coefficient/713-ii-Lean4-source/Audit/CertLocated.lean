module

public import Audit.SuitableFlag

/-! Assembly of the projective recognition conclusion of §§10.4–5. The rich-line count is the number of all selected points on the chosen projective line, including any additional geometric incidences. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Certificate
open Finset Compare Symbols ForestFill Vectors Matrix
open scoped Classical
open SimpleGraph Boards LeafSupply Catalog
variable {W : Type} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {a : W} {C : Set Model} {m n : ℕ}
    {p : Routing.Plan (Routing.comp T K N) N} {V : Finset (↥p.W)}
variable {r : Region C m p h V}
variable {b : ℕ}
open Suitable Filter

theorem located (r : Region C m p h V) (hc : Enough m N (2*b)) :
    GeoMix.Located (records C b) G N h := by
  have hp : Faithful (col r hc) := faithful_norm (point_faithful r hc)
  have hl : Faithful (row r hc) := faithful_norm (line_faithful r hc)
  have hx : ∀ i, Vectors.Normal (col r hc i) := fun i => normalized (point_ne hc i)
  have hj : ∀ l, Vectors.Normal (row r hc l) := fun l => normalized (line_ne hc l)
  refine ⟨r.points,r.lines,r.density,Fld r,Vec (Fld r),inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,reps hp hl,by simp [Vec],?_,?_,r.qmin,r.qmax⟩
  · intro i l ha
    exact (norm_inc (line_ne hc l) (point_ne hc i)).mpr (incident hc i l ha)
  rcases orientation r hc with ho|ho
  · left
    intro l
    rw [←Fintype.card_coe,←Fintype.card_coe]
    exact Suitable.direct hp hl hx hj ho l
  right
  intro i
  rw [←Fintype.card_coe,←Fintype.card_coe]
  exact Suitable.opposite hp hl hx hj ho i

def allowance (b : ℕ) := 2000000*(2*b+1)

theorem read (C : Set Model) (hm : allowance b≤m) :
    Catalog.Read C m (records C b) := by
  unfold allowance at hm
  filter_upwards [enough hm] with N hc
  intro W inst G h q K s T p hp
  obtain ⟨V,⟨r⟩⟩ := Symbols.region hp (by omega)
  exact located r hc

end Turaudit.Certificate
