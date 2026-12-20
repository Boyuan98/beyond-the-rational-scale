module

public import Audit.Orientation

/-! A connected copy in the double cover of a bipartite host projects to an ordinary injective copy. Separate injections on the two fibres alone would not suffice. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Inc
open SimpleGraph Finset
open scoped Classical
variable {W Y : Type*} {G : SimpleGraph W} {H : SimpleGraph Y}

def fold (p : W ⊕ W) : W := Sum.elim id id p

theorem fold_adj {a b : W ⊕ W} (h : (graph G.Adj).Adj a b) :
    G.Adj (fold a) (fold b) := by
  cases a <;> cases b
  · exact False.elim h
  · exact h
  · exact (show G.Adj _ _ from h).symm
  · exact False.elim h

theorem fold_eq {a b : W ⊕ W} (hs : side a=side b) (he : fold a=fold b) : a=b := by
  cases a <;> cases b
  · exact congrArg Sum.inl he
  · cases hs
  · cases hs
  · exact congrArg Sum.inr he

theorem ordinary_copy (hc : H.Connected) (hb : G.IsBipartite) (hh : H ⊑ graph G.Adj) :
    H ⊑ G := by
  obtain ⟨g⟩ := hh
  obtain ⟨c⟩ := hb
  let f : Y → W := fun x => fold (g.toHom x)
  have hm : ∀ {x y}, H.Adj x y → G.Adj (f x) (f y) :=
    fun {_ _} he => fold_adj (g.toHom.map_adj he)
  refine ⟨⟨⟨f,hm⟩,?_⟩⟩
  intro x y he
  have hfold : f x=f y := he
  have h : ∀ z, c (f z)=c (f x) ↔ side (g.toHom z)=side (g.toHom x) := by
    intro z
    have hr := (reachable_iff_reflTransGen _ _).mp (hc x z)
    induction hr with
    | refl => simp
    | @tail a b _ hab ih =>
      have hs := opposite (g.toHom.map_adj hab)
      have ht := c.valid (hm hab)
      exact (show ∀ i j k : Fin 2, ∀ p q r : Bool, i≠j → p≠q →
        (i=k ↔ p=r) → (j=k ↔ q=r) by decide) _ _ _ _ _ _ ht hs ih
  exact g.injective (fold_eq ((h y).mp (congrArg c hfold.symm)).symm hfold)

theorem no_cover (hc : H.Connected) (hb : G.IsBipartite) (hf : H.Free G) :
    H.Free (graph G.Adj) :=
  fun hh => hf (ordinary_copy hc hb hh)

end Turaudit.Inc
