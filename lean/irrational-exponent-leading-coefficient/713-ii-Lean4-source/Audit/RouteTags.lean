module

public import Audit.RouteBuild

/-! Give each matching a distinct name. Missing values can be assigned an arbitrary name, but no comparison follows from its use there. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Routing
open Selector Finset Transport Matching Boards Real Filter
open scoped Classical
variable {V : Type*} {A Z S : Finset V} {E F Y : Finset (V × V)} {N θ : ℝ}
    {C : Comp V} {i : Bool} {D : Finset (Finset (V × V))} {U : Bool → V → V} {T : V → V}
    {x y z : V}
variable {L : Type*}

def Tagged (C : Comp V) (i : Bool) (P : Labels.Partial V L) :=
  ∀ x y z t, P.good x y → P.good z t → P.tag x y = P.tag z t → C i x y z t

def member (D : Finset (Finset (V×V))) (p : V × V) (h : p ∈ covered D) : ↥D :=
  ⟨Classical.choose (covered_mem.mp h),(Classical.choose_spec (covered_mem.mp h)).1⟩

theorem in_member {p : V × V} (h : p ∈ covered D) : p ∈ (member D p h).val :=
  (Classical.choose_spec (covered_mem.mp h)).2

def name (f : ↥D ↪ L) (d : L) (p : V × V) :=
  if h : p∈covered D then f (member D p h) else d

theorem same_name {f : ↥D ↪ L} {d : L} {p q : V × V} (hp : p∈covered D)
    (hq : q∈covered D) (he : name f d p = name f d q) :
    ∃ Y ∈ D, p∈Y ∧ q∈Y := by
  rw [name,name,dite_eq_left hp,dite_eq_left hq] at he
  exact ⟨_,(member D p hp).property,in_member hp,
    (f.injective he).symm ▸ in_member hq⟩

theorem tags [Fintype L] [Nonempty L] (h : Pack C i N θ E D) (ho : off E)
    (hs : D.card ≤ Fintype.card L) :
    ∃ P : Labels.Partial V L, Tagged C i P ∧ ∀ x y, P.good x y ↔ (x,y)∈covered D := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=↥D) (β:=L) (by simpa using hs)
  let d : L := Classical.choice inferInstance
  have hj (x y z : V) (hx : (x,y)∈covered D) (hy : (x,z)∈covered D)
      (hh : name f d (x,y) = name f d (x,z)) : y=z := by
    obtain ⟨Y,he,h₁,h₂⟩ := same_name hx hy hh
    exact congrArg Prod.snd (h.matching Y he _ h₁ _ h₂ (.inl rfl))
  let P : Labels.Partial V L :=
    ⟨fun x y => (x,y)∈covered D,fun x y => name f d (x,y),
      fun _ _ hd => ho _ (h.subset hd),hj⟩
  refine ⟨P,?_,fun _ _ => Iff.rfl⟩
  intro x y z t hx hy he
  obtain ⟨Y,ht,h₁,h₂⟩ := same_name (f:=f) (d:=d) (p:=(x,y)) (q:=(z,t)) hx hy he
  exact h.compare Y ht _ h₁ _ h₂

end Turaudit.Routing
