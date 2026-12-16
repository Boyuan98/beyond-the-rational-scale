module

public import Audit.Wire
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The actual finite selector pattern is a connected, cyclic, bipartite
ordinary graph whenever the input forest has the advertised roots. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Turaudit.Inc
open SimpleGraph
open scoped Sym2
variable {P L : Type*} (I : P → L → Prop)

theorem bipartite : (graph I).IsBipartite := by
  apply IsBipartiteWith.isBipartite (s:=Set.range Sum.inl) (t:=Set.range Sum.inr)
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    cases h
  · rintro (x|x) (y|y) h
    · exact False.elim h
    · exact .inl ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
    · exact .inr ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
    · exact False.elim h

theorem cyclic {x y z : P} {a b c : L}
    (hxa : I x a) (hya : I y a) (hyb : I y b) (hzb : I z b) (hzc : I z c) (hxc : I x c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hac : a ≠ c) :
    ¬ (graph I).IsAcyclic := by
  intro ha
  have h : (graph I).Adj (.inl x) (.inr c) := hxc
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ha h)
  let G := (graph I).deleteEdges {s(.inl x,.inr c)}
  have a₁ : G.Adj (.inl x) (.inr a) :=
    deleteEdges_adj.mpr ⟨hxa, by simp [hac]⟩
  have a₂ : G.Adj (.inl y) (.inr a) :=
    deleteEdges_adj.mpr ⟨hya, by simp [hac]⟩
  have a₃ : G.Adj (.inl y) (.inr b) :=
    deleteEdges_adj.mpr ⟨hyb, by simp [Ne.symm hxy]⟩
  have a₄ : G.Adj (.inl z) (.inr b) :=
    deleteEdges_adj.mpr ⟨hzb, by simp [Ne.symm hxz]⟩
  have a₅ : G.Adj (.inl z) (.inr c) :=
    deleteEdges_adj.mpr ⟨hzc, by simp [Ne.symm hxz]⟩
  exact (((a₁.reachable.trans a₂.symm.reachable).trans a₃.reachable).trans
    a₄.symm.reachable).trans a₅.reachable

end Turaudit.Inc

namespace Turaudit.Wire
open Selector SimpleGraph
open scoped Classical
variable {n : ℕ} {A X E P L : Type*}
  (D : Specs n A X) (t : Forest X E P L)

theorem cyclic : ¬ (H D t).IsAcyclic := by
  let p : Base n A X := .inl .h
  apply Inc.cyclic (incidence D t) (x:=.inl .v) (y:=.inl (.priv (expose p) false))
    (z:=.inl (.right p)) (a:=.inl .A) (b:=.inr (.inl (.explicit p))) (c:=.inl .B)
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inl rfl
  · exact .inr (.inl ⟨rfl,.inl rfl⟩)
  all_goals simp

theorem connected (ht : Rooted t) : (H D t).Connected := by
  let v : (Point n A X E P) ⊕ (Line n A X E L) := .inl (.inl .v)
  let o : (Point n A X E P) ⊕ (Line n A X E L) := .inl (.inl .o)
  have va : (H D t).Adj v (.inr (.inl .A)) := .inl rfl
  have vb : (H D t).Adj v (.inr (.inl .B)) := .inr (.inl ⟨rfl,.inl rfl⟩)
  have vc : (H D t).Adj v (.inr (.inl .C)) := .inr (.inl ⟨rfl,.inr rfl⟩)
  have ob : (H D t).Adj o (.inr (.inl .B)) := .inl rfl
  have od : (H D t).Adj o (.inr (.inl .D)) := .inr (.inr ⟨rfl,rfl⟩)
  have rf : ∀ a : Frame, (H D t).Reachable v (.inr (.inl a)) := by
    rintro (_|_|_|_)
    · exact va.reachable
    · exact vb.reachable
    · exact vc.reachable
    · exact (vb.reachable.trans ob.symm.reachable).trans od.reachable
  have ri : ∀ i, (H D t).Reachable v (.inl (.inl i)) := by
    intro i
    have a : (H D t).Adj (.inl (.inl i)) (.inr (.inl (mainFrame D i))) := .inl rfl
    exact (rf _).trans a.symm.reachable
  have ro : ∀ w, (H D t).Reachable v (.inr (.inr (.inl w))) := by
    intro w
    have a : (H D t).Adj (.inl (.inl (triple D t w).1)) (.inr (.inr (.inl w))) := .inl rfl
    exact (ri _).trans a.reachable
  have rp : ∀ p, (H D t).Reachable v (.inl (.inr p)) := by
    intro p
    obtain ⟨e,h⟩ := ht.1 p
    have a : (H D t).Adj (.inl (.inr p)) (.inr (.inr (.inl (.leaf e false)))) := h
    exact (ro _).trans a.symm.reachable
  have r : ∀ x, (H D t).Reachable v x := by
    rintro ((i|p)|(a|w|l))
    · exact ri i
    · exact rp p
    · exact rf a
    · exact ro w
    · obtain ⟨p,h⟩ := ht.2 l
      have a : (H D t).Adj (.inl (.inr p)) (.inr (.inr (.inr l))) := h
      exact (rp _).trans a.reachable
  have : Nonempty (Point n A X E P ⊕ Line n A X E L) := ⟨v⟩
  exact ⟨fun x y => (r x).symm.trans (r y)⟩

end Turaudit.Wire
