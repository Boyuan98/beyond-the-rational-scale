module

public import Audit.CompareRead

/-! Every allowed family supports simultaneous basic comparisons without any trees. A bound of four times the number of comparisons covers the right variables. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
open SimpleGraph Boards LeafSupply
variable {W : Type} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {a : W} {C : Set Model} {m n : ℕ}
    {p : Routing.Plan (Routing.comp T K N) N} {V : Finset (↥p.W)}

def bare (U : Type) : Wire.Forest U Empty Empty Empty :=
  ⟨Empty.elim,Empty.elim,Empty.elim,Empty.elim⟩

theorem bare_slots (U : Type) : Function.Injective (ForestFill.slot (bare U)) :=
  fun x => x.1.elim

theorem bare_rooted (U : Type) : Wire.Rooted (bare U) :=
  ⟨fun x => x.elim,fun x => x.elim⟩

theorem bare_occurs (p : Routing.Plan (Routing.comp T K N) N) (V : Finset (↥p.W)) (a : W)
    (S : Finset (Atom (↥p.W))) :
    Occurs (packed p.f (named S) (bare _) (bare_slots _) (bare_rooted _)) p V a := by
  refine ⟨Subtype.val,Empty.elim,Empty.elim,Empty.elim,?_,packed_agree _ _ _⟩
  refine ⟨(Plant.point_inj p).comp Subtype.val_injective,fun e => e.elim,fun z => z.1.elim,
    fun x => x.elim,fun x => x.elim,fun x => x.elim,fun x => x.elim,
    fun j => j.elim,fun j => j.elim,fun e => e.elim,fun e => e.elim,fun j => j.elim⟩

theorem consistent (hu : Allows C m p V a) (hm : n*4≤m) : Cons p.f n := by
  intro S hs
  have hv : (support S).card≤m := (support_cost S).trans (by omega)
  have hc : Fintype.card Empty≤m := by simp
  have hh := hu _ _ _ _ _ _ (packed_within (named S) (bare_slots _) (bare_rooted _)
    (by omega) hv hc hc hc) (bare_occurs p V a S)
  obtain ⟨M,_,d|d⟩ := hh
  · exact ⟨_,meets (Classical.choice d)⟩
  · exact ⟨_,meets (Classical.choice d)⟩

theorem initial (hp : Platform C m p h) (hm : n*4≤m) : Cons p.f n := by
  obtain ⟨_,_,_,_,_,hu⟩ := hp.full
  exact consistent hu hm

end Turaudit.Compare
