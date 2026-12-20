module

public import Audit.R0

/-! Shape of R₀, including a six-cycle that survives all later gluings. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Inc
open SimpleGraph
variable {P L Q M : Type*} {I : P → L → Prop} {J : Q → M → Prop}

def HasHex (I : P → L → Prop) :=
  ∃ x y z a b c, I x a ∧ I y a ∧ I y b ∧ I z b ∧ I z c ∧ I x c ∧
    x ≠ y ∧ x ≠ z ∧ a ≠ c

theorem HasHex.cyclic (h : HasHex I) : ¬(graph I).IsAcyclic := by
  obtain ⟨_,_,_,_,_,_,a,b,c,d,e,f,g,i,j⟩ := h
  exact Inc.cyclic I a b c d e f g i j

theorem HasHex.image (h : HasHex I) (p : P → Q) (l : L → M) (hp : Function.Injective p)
    (hl : Function.Injective l) (hit : ∀ x a, I x a → J (p x) (l a)) :
    HasHex J := by
  obtain ⟨x,y,z,a,b,c,h₁,h₂,h₃,h₄,h₅,h₆,g,i,j⟩ := h
  exact ⟨p x,p y,p z,l a,l b,l c,hit _ _ h₁,hit _ _ h₂,hit _ _ h₃,hit _ _ h₄,
    hit _ _ h₅,hit _ _ h₆,hp.ne g,hp.ne i,hl.ne j⟩

theorem connected_of (x : P) (h : ∀ y, (graph I).Reachable (.inl x) (.inl y))
    (l : ∀ j, ∃ y, I y j) : (graph I).Connected := by
  have r : ∀ z, (graph I).Reachable (.inl x) z := by
    rintro (y|j)
    · exact h y
    · obtain ⟨y,hy⟩ := l j
      exact (h y).trans (Adj.reachable (show (graph I).Adj (.inl y) (.inr j) from hy))
  have : Nonempty (P ⊕ L) := ⟨.inl x⟩
  exact ⟨fun u v => (r _).symm.trans (r _)⟩

theorem share {x y : P} {j : L} (h : I x j) (h' : I y j) :
    (graph I).Reachable (.inl x) (.inl y) :=
  (Adj.reachable (show (graph I).Adj (.inl x) (.inr j) from h)).trans
    (Adj.reachable (show (graph I).Adj (.inr j) (.inl y) from h'))

end Turaudit.Inc

namespace Turaudit.R0
open SimpleGraph
variable {n : ℕ}

theorem hex (hn : Legal n) : Inc.HasHex (inc (n:=n)) := by
  have h0 := hn.1
  let u : Fin (n+1) := ⟨0,by omega⟩
  let v : Fin (n+1) := ⟨1,by omega⟩
  let w : Fin (n+1) := ⟨2,by omega⟩
  have a : v=after u := by simp [u,v,after,show 0<n by omega]
  have b : w=after v := by simp [v,w,after,show 1<n by omega]
  refine ⟨.row true u,.row true v,.row true w,.cross (full u),.cross (full v),
    .base (some false),⟨rfl,.inl rfl⟩,⟨rfl,.inr a⟩,⟨rfl,.inl rfl⟩,
    ⟨rfl,.inr b⟩,?_,?_,?_,?_,?_⟩ <;> simp [u,v,w,Fin.ext_iff,inc,side]

theorem connected (hn : Legal n) : (Inc.graph (inc (n:=n))).Connected := by
  have h0 := hn.1
  have s0 : side (0:Fin (n+1))=false := by simp [side]
  have sl : side (Fin.last n)=true := by simp [side,hn.2]
  let G := Inc.graph (inc (n:=n))
  let p := fun i : Fin (n+1) => Pt.row true i
  have rx : ∀ i, G.Reachable (.inl (.z (Fin.last n))) (.inl (p i)) := by
    intro i
    have h1 : G.Reachable (.inl (.z (Fin.last n))) (.inl (.z i)) :=
      Inc.share (I:=inc) (j:=.base none) rfl rfl
    exact h1.trans (Inc.share (I:=inc) (j:=.cross (full i)) rfl ⟨rfl,.inl rfl⟩)
  apply Inc.connected_of (.z (Fin.last n))
  · rintro (⟨b,i⟩|i)
    · exact (rx i).trans (Inc.share (I:=inc) (j:=.base (some (side i))) rfl rfl)
    · exact Inc.share (I:=inc) (j:=.base none) rfl rfl
  · rintro (f|j)
    · rcases f with _|(_|_)
      · exact ⟨.z 0,rfl⟩
      · exact ⟨p 0,congrArg some s0⟩
      · exact ⟨p (Fin.last n),congrArg some sl⟩
    · exact ⟨.z j.val.2,rfl⟩

end Turaudit.R0
