module

public import Exact.ChartLeaf

/-! Every physical drawing is obtained on the entire point stock from one field embedding and one linear frame. -/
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


variable [Fintype R]
theorem representation (D : Drawing G R) (r : Region C m p h V) (hc : Enough m N b₀) :
    ∃ (φ : Fld r →+* R) (U : Vec R ≃ₗ[R] Vec R),
      ∀ x : Pt r, Rel (via φ (Certificate.point r hc x)) (U (D.v x.val)) := by
  obtain ⟨H,d⟩ := D.chart T r.a r.stock.left
  let w := d.world p
  let t : R := w.X (Vectors.base r.D).2.val
  let δ : R := diff w (Vectors.base r.D)
  have hδ : δ≠0 := (d.all p (leaf_cost r.D (Vectors.base r.D).1 (Vectors.base r.D).2)).1
  let U := Vectors.frame H (D.left H r.a) t δ (dim R) hδ
  let φ := d.hom r.D
  have arm (z : Twig r) : Rel (via φ z.vec) (dualFrame U (D.v (main T z.e))) := by
    have hz : via φ z.vec=leafLine
        ((D.right H (Plant.point p z.b.val)-D.right H (Plant.point p z.c.val))/δ)
        ((D.right H (Plant.point p z.b.val)-t)/δ) := d.all p z.cost
    rw [hz,z.hb,z.hc]
    exact d.leaf z.mem t δ hδ
  have hf (z : Fork r) : Rel (via φ z.vec) (U (D.v z.root.val)) := by
    have hz : via φ z.vec=via φ (z.arm false).vec ⨯₃ via φ (z.arm true).vec :=
      (d.all p z.cost).2
    rw [hz]
    exact D.merge (z.elig false).onLine.symm (z.elig true).onLine.symm
      (z.sep false true (by decide) 4 4) (dualFrame U) U (dual_dot U)
        (arm (z.arm false)) (arm (z.arm true))
  refine ⟨φ,U,?_⟩
  intro x
  have hv := hf (Certificate.fixed r hc x)
  rw [fixed_root] at hv
  exact hv

end Drawing
end Turaudit.Exact
