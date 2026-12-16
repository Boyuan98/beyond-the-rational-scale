module

public import Audit.SmallVariation

/-! An edge of the intersection at the ordered pair (x,x') is represented by the two original steps. Their other coordinates agree. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
variable {V : Finset (Twin W)} {e f : Twin W}

def pole (e : Twin W) := (e.1.z,e.2.z)
def endpt (b : Bool) (e : Twin W) := e.1.r b
def anchor (b : Bool) (e : Twin W) := (pole e,endpt b e)

structure Links (L : Finset (Single W)) (U : Finset (Twin W)) : Prop where
  left : ∀ e ∈ U, e.1 ∈ L
  right : ∀ e ∈ U, e.2 ∈ L
  same : ∀ e ∈ U, e.1.r=e.2.r
  apart : ∀ e ∈ U, e.1.z≠e.2.z

theorem Links.sub (h : Links L U) (hs : V ⊆ U) : Links L V :=
  ⟨fun _ hu => h.left _ (hs hu),fun _ hu => h.right _ (hs hu),
    fun _ hu => h.same _ (hs hu),fun _ hu => h.apart _ (hs hu)⟩

theorem Links.eq (h : Links L U) (sh : Shape L D) (he : e ∈ U) (hf : f ∈ U)
    (hp : pole e=pole f) (hr : e.1.r=f.1.r) : e=f := by
  refine Prod.ext (sh.unique _ (h.left _ he) _ (h.left _ hf) (congrArg Prod.fst hp) hr) ?_
  exact sh.unique _ (h.right _ he) _ (h.right _ hf) (congrArg Prod.snd hp)
    ((h.same _ he).symm.trans (hr.trans (h.same _ hf)))

theorem Links.code (h : Links L U) (sh : Shape L D) (he : e ∈ U) (hf : f ∈ U)
    (hp : pole e=pole f) (hx : endpt b e=endpt b f) (hy : endpt (!b) e=endpt (!b) f) :
    e=f := h.eq sh he hf hp (both (b:=b) hx hy)

def doubles (U : Finset (Twin W)) := FinCount.twins U pole
def pick (p : Twin W × Twin W) : Twin W := (p.1.1,p.2.1)
def aux (p : Twin W × Twin W) : Twin W := (p.1.2,p.2.2)

theorem Links.inside (h : Links L U) (t : Twin W × Twin W) (ht : t ∈ doubles U) :
    pick t ∈ FinCount.twins L Low.Step.z ∧ aux t ∈ FinCount.twins L Low.Step.z := by
  obtain ⟨⟨he,hf⟩,hp⟩ := FinCount.twins_mem.mp ht
  exact ⟨FinCount.twins_mem.mpr ⟨⟨h.left _ he,h.left _ hf⟩,congrArg Prod.fst hp⟩,
    FinCount.twins_mem.mpr ⟨⟨h.right _ he,h.right _ hf⟩,congrArg Prod.snd hp⟩⟩

theorem Links.sides (h : Links L U) (b : Bool) (t : Twin W × Twin W)
    (ht : t ∈ doubles U) : atSide pick b t=atSide aux b t := by
  obtain ⟨⟨he,hf⟩,_⟩ := FinCount.twins_mem.mp ht
  exact Prod.ext (congrFun (h.same _ he) b) (congrFun (h.same _ hf) b)

theorem Links.centre (h : Links L U) (sh : Shape L D) (hf : Few L Low.Step.z F)
    (b : Bool) : Limit (doubles U) (atSide pick b) (atZ pick) (L.card*F) := by
  intro g
  apply le_trans _ (twins_up hf)
  apply card_le_card_of_injOn aux
  · exact fun _ he => (h.inside _ (mem_filter.mp he).1).2
  · intro t ht u hu he
    obtain ⟨ht',h₁⟩ := mem_filter.mp ht
    obtain ⟨hu',h₂⟩ := mem_filter.mp hu
    have hs : atSide pick b t=atSide pick b u := by
      rw [h.sides _ _ ht',h.sides _ _ hu']
      exact Prod.ext (congrArg (fun p : Twin W => p.1.r b) he)
        (congrArg (fun p : Twin W => p.2.r b) he)
    have hz := h₁.trans ((congrArg g hs).trans h₂.symm)
    obtain ⟨⟨ht₁,ht₂⟩,hp⟩ := FinCount.twins_mem.mp ht'
    obtain ⟨⟨hu₁,hu₂⟩,hq⟩ := FinCount.twins_mem.mp hu'
    have hx : pole t.1=pole u.1 := Prod.ext hz (congrArg (fun p : Twin W => p.1.z) he)
    have hy := hp.symm.trans (hx.trans hq)
    exact Prod.ext (h.eq sh ht₁ hu₁ hx ((h.same _ ht₁).trans
      ((congrArg (fun p : Twin W => p.1.r) he).trans (h.same _ hu₁).symm)))
      (h.eq sh ht₂ hu₂ hy ((h.same _ ht₂).trans
      ((congrArg (fun p : Twin W => p.2.r) he).trans (h.same _ hu₂).symm)))

end Turaudit.Small
