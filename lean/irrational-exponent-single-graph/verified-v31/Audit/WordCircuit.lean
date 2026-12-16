module

public import Audit.WordCycle

/-! Project the 1000-edge walk to a cyclically ordered list of oriented auxiliary edges, with full disjointness of state and edge labels. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
variable {W : Type*} {S : Finset (Arrow W)}

def node (e : Time → Arrow W) (j : Time) := (e j).state (parity j)

structure Circuit (S : Finset (Arrow W)) (e : Time → Arrow W) : Prop where
  mem : ∀ j, e j∈S
  step : ∀ j : Step, (e j.castSucc).state (!parity j.castSucc)=node e j.succ
  wrap : (e 999).state false=node e 0
  labels : ∀ j k, j≠k → Disjoint (label (e j)) (label (e k))
  tags : ∀ j k, j≠k → Disjoint (tag (node e j)) (tag (node e k))

theorem orient (hl : Darts.Loop (net W) S 1000) : ∃ e, Circuit S e := by
  obtain ⟨a,b,hm,hb,he,ht⟩ := hl
  let f := shift (b 0)
  have hp : ∀ j, b (f j)=parity j := departure (fun i j h => (hb i j h).1)
  let e := a ∘ f
  have hc (j k : Time) (hs : Next j k) :
      (e j).state (!parity j)=node e k := by
    have h := (hb (f j) (f k) (shift_next _ hs)).2
    rw [hp,hp] at h
    exact h
  refine ⟨e,fun j => hm (f j),fun j => hc _ _ (Or.inl rfl),hc 999 0 (Or.inr ⟨rfl,rfl⟩),?_,?_⟩
  · exact fun j k h => he (f j) (f k) ((shift_inj _).ne h)
  intro j k h
  have ha := ht (f j) (f k) ((shift_inj _).ne h)
  rw [hp,hp] at ha
  exact ha

end Turaudit.Transport
