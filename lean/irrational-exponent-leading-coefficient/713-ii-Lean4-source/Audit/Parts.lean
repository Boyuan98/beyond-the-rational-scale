module

public import Audit.OneGraph

/-! Represent any ordinary bipartite graph as an incidence graph, with a true isomorphism including isolated vertices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Inc
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} {H : SimpleGraph V}

abbrev LeftSide (c : H.Coloring (Fin 2)) := {x // c x=0}
abbrev RightSide (c : H.Coloring (Fin 2)) := {x // ¬c x=0}
def relation (c : H.Coloring (Fin 2)) (x : LeftSide c) (y : RightSide c) : Prop :=
  H.Adj x.val y.val

def parts (c : H.Coloring (Fin 2)) : graph (relation c) ≃g H where
  toEquiv := Equiv.sumCompl fun x => c x=0
  map_rel_iff' := by
    rintro (x|x) (y|y)
    · exact ⟨fun he => False.elim (c.valid he (x.property.trans y.property.symm)),False.elim⟩
    · exact Iff.rfl
    · exact H.adj_comm _ _
    · have ht : c x.val = c y.val :=
        (show ∀ i j : Fin 2, i≠0 → j≠0 → i=j by decide) _ _ x.property y.property
      exact ⟨fun he => False.elim (c.valid he ht),False.elim⟩

theorem has_edge (c : H.Coloring (Fin 2)) (he : ∃ x y, H.Adj x y) :
    Nonempty (Glue.Edge (relation c)) := by
  obtain ⟨x,y,hxy⟩ := he
  have h := (parts c).symm.toCopy.toHom.map_adj hxy
  generalize (parts c).symm.toCopy.toHom x = a at h
  generalize (parts c).symm.toCopy.toHom y = b at h
  rcases a with p|p <;> rcases b with l|l
  · exact False.elim h
  · exact ⟨⟨(p,l),h⟩⟩
  · exact ⟨⟨(l,p),h⟩⟩
  · exact False.elim h

end Turaudit.Inc
