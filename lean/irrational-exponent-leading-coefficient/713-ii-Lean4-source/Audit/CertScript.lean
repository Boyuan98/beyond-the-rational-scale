module

public import Audit.CertPlot

/-! The names of one test are exactly those used in the comparison list, the leaf slots and the two fixed reference indices. All are mapped to their original host vertices. -/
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
variable {I P L : Type}
variable {d : Plot r I P L}
variable [Fintype I] (d : Plot r I P L) (S : Finset (Atom (↥p.W)))

def Plot.names := (Compare.support S ∪ used d.name) ∪
  {(base r.D).1.val,(base r.D).2.val}

theorem Plot.named : Named S (d.names S) :=
  (Compare.named S).more (fun _ h => mem_union_left _ (mem_union_left _ h))

theorem Plot.card : (d.names S).card≤S.card*4+Fintype.card I*4+2 := by
  have hu := few d.name
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool] at hu
  have hh : ({(base r.D).1.val,(base r.D).2.val} : Finset (↥p.W)).card≤2 :=
    (card_insert_le _ _).trans_eq (by rw [card_singleton])
  unfold Plot.names
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (support_cost _) (by omega))) hh)

def Plot.idx (z : (I × Bool) × Bool) : ↥(d.names S) :=
  ⟨d.name z,mem_union_left _ (mem_union_right _ (present d.name z))⟩

def Plot.tree : Wire.Forest ↥(d.names S) (I × Bool) P L where
  first e := d.idx S (e,false)
  second e := d.idx S (e,true)
  root e := some (d.root e.1)
  parent := d.parent

theorem Plot.slot (z : (I × Bool) × Bool) : ForestFill.slot (d.tree S) z=d.idx S z := by
  rcases z with ⟨e,a⟩
  cases a <;> rfl

theorem Plot.apart_slots : Function.Injective (ForestFill.slot (d.tree S)) := by
  intro x y he
  rw [d.slot,d.slot] at he
  exact d.distinct (congrArg Subtype.val he)

theorem Plot.rooted : Wire.Rooted (d.tree S) := by
  refine ⟨?_,d.hit⟩
  intro j
  obtain ⟨i,rfl⟩ := d.onto j
  exact ⟨(i,false),rfl⟩

def Plot.script := packed p.f (d.named S) (d.tree S) (d.apart_slots S) (d.rooted S)

theorem Plot.trunk : (d.script S).tree=d.tree S := rfl

theorem Plot.occurs : Occurs (d.script S) p V r.a := by
  refine ⟨Subtype.val,d.tipLeaf,fun x => (d.x x).val,fun l => (d.j l).val,?_,
    packed_agree _ _ _⟩
  refine ⟨(Plant.point_inj p).comp Subtype.val_injective,fun e => (array d.z e).mem,
    ?_,d.unique 0,d.unique 2,Subtype.val_injective.comp d.px,Subtype.val_injective.comp d.lj,
    fun l => r.stock.off _ (d.j l).property,fun j => r.stock.outside _ (d.x j).property,
    fun e l => ⟨d.avoid e.1 e.2 4 l,d.avoid e.1 e.2 5 l⟩,?_,d.adj⟩
  · intro z
    rw [d.trunk,d.slot]
    exact d.place z
  intro e i he
  have hh : d.root e.1=i := Option.some.inj he
  subst i
  rw [←d.here]
  exact ((d.z e.1).elig e.2).onLine

end Turaudit.Certificate
