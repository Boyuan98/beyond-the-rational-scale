module

public import Audit.VectorTransfer

/-! A point certificate uses two eligible leaves with disjoint sets of six exposed entries. Its two leaf lines are computed with the same two reference indices for the entire region. -/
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

abbrev Pt (r : Region C m p h V) := ↥r.points
abbrev Ln (r : Region C m p h V) := ↥r.lines
abbrev Fld (r : Region C m p h V) := Carrier r.D

structure Twig (r : Region C m p h V) where
  e : Leaf W
  mem : e∈leaves T (raw p V) r.a
  b : ↥V
  c : ↥V
  hb : Plant.point p b.val=LeafSupply.right e
  hc : Plant.point p c.val=mate e

def twig (r : Region C m p h V) (e : Leaf W) (he : e∈leaves T (raw p V) r.a) :
    Twig r :=
  let b := (raw_mem.mp (in_right he)).choose
  let c := (raw_mem.mp (in_mate he)).choose
  let hb := (raw_mem.mp (in_right he)).choose_spec
  let hc := (raw_mem.mp (in_mate he)).choose_spec
  ⟨e,he,⟨b,hb.1⟩,⟨c,hc.1⟩,hb.2,hc.2⟩

def Twig.vec (z : Twig r) := source r.D z.b z.c

structure Fork (r : Region C m p h V) where
  root : Pt r
  arm : Bool → Twig r
  elig : ∀ b, Eligible T (arm b).e root.val
  sep : ∀ b c, b≠c → Separate T (arm b).e (arm c).e

def Fork.vec (z : Fork r) := (z.arm false).vec ⨯₃ (z.arm true).vec

def Apart (x y : Fork r) := ∀ b c, Separate T (x.arm b).e (y.arm c).e

def Avoid (x : Fork r) (F : Finset W) := ∀ b d, fields T d (x.arm b).e ∉ F

theorem Apart.symm {x y : Fork r} (h : Apart x y) : Apart y x :=
  fun i j b c => (h j i c b).symm

theorem Avoid.apart {x y : Fork r} (h : Avoid x (taken T fun i => (y.arm i).e)) : Apart x y :=
  fun b c i j he => h b i (he.symm ▸ in_taken c j)

def array {I : Type} (x : I → Fork r) (e : I × Bool) := (x e.1).arm e.2

theorem array_sep {I : Type} {x : I → Fork r}
    (hx : ∀ i j, i≠j → Apart (x i) (x j)) (e e' : I × Bool) (hn : e≠e') :
    Separate T (array x e).e (array x e').e := by
  rcases e with ⟨i,b⟩
  rcases e' with ⟨j,c⟩
  by_cases hi : i=j
  · subst j
    exact (x i).sep b c (fun hc => hn (Prod.ext rfl hc))
  exact hx i j hi b c

end Turaudit.Certificate
