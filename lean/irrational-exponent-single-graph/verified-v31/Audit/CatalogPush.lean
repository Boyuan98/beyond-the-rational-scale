module

public import Audit.CatalogPull

/-! Push each local scene into the canonical index sets, respecting arbitrary repeats in assertions. Then read the actual failing list and pull back the resulting diagram. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Catalog
open SimpleGraph Finset PG Module Selector
open scoped Classical
open Boards LeafSupply ForestFill
variable {A X E P L : Type} {n m : ℕ}
variable {u : Script A X E P L} {M : Model} {C : Set Model}
variable {F : Sheet n m} {i : Fin n}
variable {W : Type} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {R Y Z : Finset W} {a : W} {v : X → W} {f : E → Leaf W}
    {y : P → W} {l : L → W}
    {p : Routing.Plan (Routing.comp T K N) N} {V : Finset (↥p.W)} {x : X → ↥p.W}
variable {A' X' E' P' L' : Type} (α : A ≃ A') (ξ : X ≃ X') (ε : E ≃ E') (π : P ≃ P')
    (ζ : L ≃ L')

theorem map_some {I J : Type} (b : I ≃ J) {t : Option I} {y : J}
    (h : t.map b=some y) : t=some (b.symm y) := by
  cases t with
  | none => cases h
  | some x => exact congrArg some (b.eq_symm_apply.mpr (Option.some.inj h))

theorem Scene.rename (hs : Scene u T R a v f y l) :
    Scene (relabel α ξ ε π ζ u) T R a (v ∘ ξ.symm)
      (f ∘ ε.symm) (y ∘ π.symm) (l ∘ ζ.symm) := by
  refine ⟨hs.vars.comp ξ.symm.injective,fun e => hs.leaf (ε.symm e),?_,
    hs.firsts.comp ε.symm.injective,hs.colours.comp ε.symm.injective,
    hs.points.comp π.symm.injective,hs.lines.comp ζ.symm.injective,
    fun j => hs.off (ζ.symm j),fun j => hs.outside (π.symm j),
    fun e j => hs.clear (ε.symm e) (ζ.symm j),?_,?_⟩
  · rintro ⟨e,b⟩
    simp only [relabel,Function.comp_apply,slot_rename,Equiv.symm_apply_apply]
    exact hs.places (ε.symm e,b)
  · intro e j he
    exact hs.root (ε.symm e) (π.symm j) (map_some π he)
  · intro j d hj
    exact hs.parent (π.symm j) (ζ.symm d) (map_some ζ hj)

theorem Occurs.rename (h : Occurs u p V a) : Occurs (relabel α ξ ε π ζ u) p V a := by
  obtain ⟨x,f,y,l,hs,he⟩ := h
  refine ⟨x ∘ ξ.symm,_,_,_,hs.rename α ξ ε π ζ,?_⟩
  intro j
  simp only [relabel,Function.comp_apply,Equiv.symm_apply_apply]
  exact he _

theorem applies [Fintype A] [Fintype X] [Fintype E] [Fintype P] [Fintype L]
    (h : ForestFill.Local (book C m) p V a) (hn : Routing.Large N)
    (hu : within u m) (ho : Occurs u p V a) : Pass C u := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hu
  let s : Arity m := ⟨⟨_,Nat.lt_succ_of_le h₁⟩,⟨_,Nat.lt_succ_of_le h₂⟩,
    ⟨_,Nat.lt_succ_of_le h₃⟩,⟨_,Nat.lt_succ_of_le h₄⟩,⟨_,Nat.lt_succ_of_le h₅⟩⟩
  let u' := relabel (Fintype.equivFin A) (Fintype.equivFin X) (Fintype.equivFin E)
    (Fintype.equivFin P) (Fintype.equivFin L) u
  exact back _ _ _ _ _ (valid (t:=⟨s,u'⟩) h hn (ho.rename (Fintype.equivFin A)
    (Fintype.equivFin X) (Fintype.equivFin E) (Fintype.equivFin P) (Fintype.equivFin L)))

end Turaudit.Catalog
