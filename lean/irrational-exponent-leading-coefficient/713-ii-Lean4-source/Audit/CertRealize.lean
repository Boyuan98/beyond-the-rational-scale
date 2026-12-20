module

public import Audit.CertFrame

/-! The simultaneous realization lemma. Every requested comparison and every branch of the forest is read in a single oriented model, using a single linear isomorphism. -/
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
variable {U I P L : Type}

def Oriented (C : Set Model) (M : Model) := M∈C ∨ ∃ M'∈C, M=M'.dual

structure View (w : World U) (parent : P → Option L) where
  frame : w.M.V ≃ₗ[w.M.K] Vec w.M.K
  pt : P → w.M.Pt
  ln : L → w.M.Ln
  pi : Function.Injective pt
  li : Function.Injective ln
  on : ∀ i j, parent i=some j → PG.onLine w.M.r (pt i) (ln j)

variable {w : World U} {parent : P → Option L}

def View.pv (v : View w parent) (i : P) := v.frame (w.M.r.pt (v.pt i))
def View.l (v : View w parent) (j : L) := covector v.frame (w.M.r.ln (v.ln j))

theorem View.points (v : View w parent) : Faithful v.pv :=
  ⟨fun i => (Vectors.points w.M.r v.frame).1 (v.pt i),
    fun _ _ h => v.pi ((Vectors.points w.M.r v.frame).2 _ _ h)⟩

theorem View.lines (v : View w parent) : Faithful v.l :=
  ⟨fun j => (Vectors.lines w.M.r v.frame).1 (v.ln j),
    fun _ _ h => v.li ((Vectors.lines w.M.r v.frame).2 _ _ h)⟩

theorem View.pair (v : View w parent) {i : P} {j : L} (h : parent i=some j) :
    v.pv i ⬝ᵥ v.l j=0 := by
  rw [dotProduct_comm]
  exact (covector_eval v.frame _ _).trans (v.on i j h)

variable [Fintype I] (d : Plot r I P L) (S : Finset (Atom (↥p.W)))
    {M : Model} (u : Diagram M (d.script S)) (hu : d.check (Compare.read u))

def Plot.view : View (Compare.read u) d.parent where
  frame := d.frame S u hu
  pt i := u.pt (.root i)
  ln j := u.ln (.root j)
  pi := fun _ _ he => Dot.root.inj (u.pi he)
  li := fun _ _ he => Bar.root.inj (u.li he)
  on := fun i j h => u.inc (.root i) (.root j) h

variable [Fintype P] [Fintype L]

theorem Plot.realize {A : World (↥p.W) → Prop} (hc : Enough m N b) (hs : Small I P L b)
    (ha : Cost p.f n A) (hn : n≤300000*(b+1)) :
    ∃ w : World (↥p.W), Oriented C w.M ∧ A w ∧ ∃ v : View w d.parent,
      ∀ i, Rel (via (val r.D w) (d.z i).vec) (v.pv (d.root i)) := by
  obtain ⟨S,hS,hg⟩ := ha.both d.cost
  obtain ⟨M,hM,ht⟩ := d.passes S hc hs (by have := hs.indices;omega)
  rcases ht with ⟨⟨u⟩⟩|⟨⟨u⟩⟩
  · obtain ⟨ha',hu⟩ := hg _ (Compare.meets u)
    exact ⟨_,.inl hM,ha',d.view S u hu,d.image S u hu⟩
  obtain ⟨ha',hu⟩ := hg _ (Compare.meets u)
  exact ⟨_,.inr ⟨M,hM,rfl⟩,ha',d.view S u hu,d.image S u hu⟩

end Turaudit.Certificate
