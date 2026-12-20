module

public import Exact.ChartWorld

/-! The line recovered from each anchored leaf agrees with the physical line up to the same frame. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Matrix Vectors Boards PG Module
open scoped Classical


namespace Drawing
variable {W R : Type} [Field R] [Fintype W] {G : SimpleGraph W} {D : Drawing G R}
    {x y a b : W} {s : UnitScale} {q : ℕ} {T : Tables s G q}
    {H : PG.Axes R (Vec R)} {i : Bool} (d : D.Aligned T H)
open Selector
variable {K : ℕ} {N : ℝ}
    {p : Routing.Plan (Routing.comp T K N) N}
open LeafSupply Symbols Certificate ForestFill
variable {N' h : ℝ} {C : Set Catalog.Model} {m n b₀ : ℕ} {V : Finset (↥p.W)}
  {r : Region C m p h V}


omit [Fintype W] in
theorem merge {x y z : W} (D : Drawing G R) (hx : G.Adj x z) (hy : G.Adj y z)
    (hn : x≠y) (A B : Vec R ≃ₗ[R] Vec R)
    (he : ∀ w t, A w ⬝ᵥ B t=w ⬝ᵥ t) {u v : Vec R}
    (hu : Rel u (A (D.v x))) (hv : Rel v (A (D.v y))) :
    Rel (u ⨯₃ v) (B (D.v z)) := by
  apply (hu.cross hv).trans
  refine Vectors.join (cross_ne ((map_ne_zero_iff _ A.injective).mpr (D.nz _))
    ((map_ne_zero_iff _ A.injective).mpr (D.nz _)) ?_) ((map_ne_zero_iff _ B.injective).mpr
    (D.nz _)) ((he _ _).trans (D.inc hx)) ((he _ _).trans (D.inc hy))
  rintro ⟨c,hc,h⟩
  exact D.sep hx hy hn ⟨c,hc,A.injective (by rw [map_smul];exact h)⟩

def dualFrame (U : Vec R ≃ₗ[R] Vec R) := (toForm R).trans (covector U)

theorem dual_dot (U : Vec R ≃ₗ[R] Vec R) (x y : Vec R) :
    dualFrame U x ⬝ᵥ U y=x ⬝ᵥ y := covector_eval U (toForm R x) y

include d in
theorem Aligned.subtract {A : Finset W} {e : Leaf W} (he : e∈leaves T A a) :
    D.left H (first e)-D.left H a=D.right H (LeafSupply.right e)-D.right H (mate e) := by
  have h₁ : D.right H (LeafSupply.right e)=D.left H (first e)+D.tint H false (colour T e) :=
    (d.observe (cell_iff.mp (main_cell he)).2).1
  have h₂ : D.right H (mate e)=D.left H (anchor e)+D.tint H false (ink T e.2) :=
    (d.observe (cell_iff.mp (mate_cell he)).2).1
  rw [LeafSupply.fixed he,←equal_colour he] at h₂
  rw [h₁,h₂]
  ring

include d in
theorem Aligned.leaf {A : Finset W} {e : Leaf W} (he : e∈leaves T A a)
    (t δ : R) (hδ : δ≠0) :
    let U := Vectors.frame H (D.left H a) t δ (dim R) hδ
    Rel (leafLine ((D.right H (LeafSupply.right e)-D.right H (mate e))/δ)
      ((D.right H (LeafSupply.right e)-t)/δ))
      (dualFrame U (D.v (main T e))) := by
  intro U
  have ha := in_first he
  have hb := (Tables.roles (cell_iff.mp (main_cell he)).2).2.1
  have h₁ := left_frame H (D.left H a) t δ (dim R) hδ (d.atA ha).1 (d.atA ha).2
  have h₂ := right_frame H (D.left H a) t δ (dim R) hδ (d.atB hb).2.1 (d.atB hb).1
  have hs := Tables.line_used (in_tab (main_cell he))
  have hj : G.Adj (first e) (main T e) := Tables.incident hs (.inl rfl)
  have hl : G.Adj (LeafSupply.right e) (main T e) := Tables.incident hs (.inr (.inl rfl))
  rw [←d.subtract he]
  apply D.merge hj hl (Tables.separate ha hb (by decide)) U (dualFrame U) _ h₁ h₂
  intro w v
  rw [dotProduct_comm,dual_dot,dotProduct_comm]

end Drawing
end Turaudit.Exact
