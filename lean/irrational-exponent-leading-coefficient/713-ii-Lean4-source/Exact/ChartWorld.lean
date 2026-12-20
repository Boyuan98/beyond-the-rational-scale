module

public import Exact.Word

/-! A single assignment for every comparison in the physical chart, and the resulting field embedding. -/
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
    (p : Routing.Plan (Routing.comp T K N) N)


def Aligned.unit (z : Routing.Values T K N) : Rˣ :=
  ⟨D.right H z.val,(D.right H z.val)⁻¹,mul_inv_cancel₀ (d.nz (Plant.start_index z)),
    inv_mul_cancel₀ (d.nz (Plant.start_index z))⟩

theorem Aligned.comparison {x y z t : Routing.Values T K N}
    (h : Routing.comp T K N i x y z t) :
    FieldComp R i (d.unit x) (d.unit y) (d.unit z) (d.unit t) := by
  cases i <;> exact d.compared h

include d in
theorem Aligned.labels (v : Fin 4 → ↥p.W)
    (h : p.f i (v 0,v 1)=p.f i (v 2,v 3)) :
    Catalog.equation i (D.right H ∘ Plant.point p ∘ v) := by
  obtain ⟨a,b,t,u,l,r,h₁,h₂,h₃,h₄⟩ := routes_rep p.R (p.meaning i v h)
  have he := representative (a:=d.unit ∘ p.R.base ∘ v) (d:=i)
    ⟨d.unit a,d.unit b,d.unit t,d.unit u,d.unit l,d.unit r,
      d.comparison h₁,d.comparison h₂,d.comparison h₃,d.comparison h₄⟩
  have hv : p.R.base=(fun z : ↥p.W => z.val) := funext p.proper.base
  rw [hv] at he
  cases i <;> exact he

variable [Fintype R]
abbrev emptyModel (R : Type) [Field R] [Fintype R] : Catalog.Model where
  K := R
  V := Vec R
  Pt := Empty
  Ln := Empty
  r := ⟨Empty.elim,Empty.elim,fun x => x.elim,fun x => x.elim,fun x => x.elim,fun x => x.elim⟩
  dim := dim R

def Aligned.world : Compare.World (↥p.W) where
  M := emptyModel R
  X := D.right H ∘ Plant.point p
  nz z := d.nz (Plant.start_index z.val)

theorem Aligned.meets (S : Finset (Compare.Atom (↥p.W))) :
    Compare.Meets p.f (d.world p) S := by
  intro a _
  refine ⟨fun he => Plant.point_inj p (d.distinct (Plant.start_index a.2.1.1.val)
      (Plant.start_index a.2.2.1.val) he),?_⟩
  intro h
  exact Compare.reverse (w:=d.world p) (v:=Compare.args a) (b:=a.1) (d.labels p (Compare.args a) h)

theorem Aligned.all {n : ℕ} {P : Compare.World (↥p.W) → Prop} (h : Compare.Cost p.f n P) :
    P (d.world p) := by
  obtain ⟨s,_,hs⟩ := h
  exact hs _ (d.meets p s)

open Symbols
variable {p} {V : Finset (↥p.W)} {Y : Type} [Fintype Y]

def Aligned.hom (A : Symbols.Data p.f V Y) : Carrier A →+* R where
  toFun := Symbols.val A (d.world p)
  map_zero' := d.all p (zero_fact A)
  map_one' := d.all p (one_fact A)
  map_add' x y := d.all p (add_fact A x y)
  map_mul' x y := d.all p (mul_fact A x y)

end Drawing
end Turaudit.Exact
