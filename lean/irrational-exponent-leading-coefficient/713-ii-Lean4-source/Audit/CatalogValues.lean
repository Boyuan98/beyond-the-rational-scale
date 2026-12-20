module

public import Audit.CatalogModel

/-! Every named right variable, including one not occurring in any assertion, is nonzero and distinct in each oriented diagram. No global field is fixed across diagrams. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Catalog
open SimpleGraph Finset PG Module Selector
open scoped Classical
variable {A X E P L : Type} {n m : ℕ}
variable {u : Script A X E P L} {M : Model} {C : Set Model}
variable (d : Diagram M u)

def Diagram.p (x : Dot X E P) := M.r.pt (d.pt x)
def Diagram.l (j : Bar E L) := M.r.ln (d.ln j)

theorem Diagram.unique {x y : Dot X E P} {i j : Bar E L}
    (hne : x≠y) (hij : i≠j)
    (a : d.l i (d.p x)=0) (b : d.l i (d.p y)=0) (c : d.l j (d.p x)=0) :
    d.l j (d.p y)≠0 :=
  fun h => hij (d.li (PG.linear M.r M.dim (fun e => hne (d.pi e)) a b c h))

theorem Diagram.frame {x : Dot X E P} {f : Wire.Frame} (hf : fromFrame x f) :
    d.l (.frame f) (d.p x)=0 := d.inc _ _ hf

theorem Diagram.vA : d.l (.frame .A) (d.p .v)=0 := d.frame (.inl rfl)
theorem Diagram.vB : d.l (.frame .B) (d.p .v)=0 := d.frame (.inr (.inl rfl))
theorem Diagram.oB : d.l (.frame .B) (d.p .o)=0 := d.frame (.inl rfl)
theorem Diagram.oD : d.l (.frame .D) (d.p .o)=0 := d.frame (.inr rfl)
theorem Diagram.nameB (x : X) : d.l (.frame .B) (d.p (.name x))=0 := d.frame rfl

theorem Diagram.a0 (x : X) : d.chart.a (d.p (.name x)) ≠ 0 :=
  fun e => d.unique (y:=.name x) (by simp) (by simp) d.vB (d.nameB x) d.vA ((d.a _).mp e)

theorem Diagram.b0 (x : X) : d.chart.b (d.p (.name x))=0 := (d.b _).mpr (d.nameB x)

theorem Diagram.d0 (x : X) : d.chart.d (d.p (.name x)) ≠ 0 := by
  rw [d.d]
  exact d.unique (by simp) (by simp) d.oB (d.nameB x) d.oD

def Diagram.value (x : X) := PG.right d.chart (d.p (.name x))

theorem Diagram.nonzero (x : X) : d.value x≠0 := div_ne_zero (d.d0 x) (d.a0 x)

theorem Diagram.injective : Function.Injective d.value := by
  intro x y h
  have he := right_unique d.chart M.dim (d.b0 x) (d.b0 y) (d.a0 x) (d.a0 y) h
  exact Dot.name.inj (d.pi (M.r.pt_inj _ _ _ he))

theorem Diagram.fact (j : A) : equation (u.kind j) (d.value ∘ u.arg j) := d.check j

end Turaudit.Catalog
