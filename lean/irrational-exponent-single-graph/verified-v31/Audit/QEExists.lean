module

public import Audit.QEPivot

/-! Eliminate a conjunction of arbitrary univariate equations and a single inequation. This includes specializations making all equations identically zero. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {R : Type} [CommRing R] {f p q : R[X]}

theorem somewhere {K : Type} [Field K] [Infinite K] {g : K[X]} :
    (∃ x, g.eval x≠0) ↔ g≠0 := by
  constructor
  · rintro ⟨x,h⟩ rfl
    exact h (eval_zero)
  intro h
  by_contra! he
  exact h (Polynomial.funext fun x => by rw [he,eval_zero])

theorem conjunction (S : Finset R[X]) (q : R[X]) :
    Visible (fun w : Env R => ∃ x, Fits S q w x) := by
  have h₁ := (all (fun f : ↥S => vanishes f.val)).and (vanishes q).not
  have h₂ := any (fun f : ↥S => pivot f.val q S)
  apply (h₁.or h₂).iff
  intro w
  constructor
  · rintro (⟨h,hn⟩|⟨f,_,x,_,hx⟩)
    · obtain ⟨x,hx⟩ := somewhere.mpr hn
      refine ⟨x,?_,hx⟩
      intro f hf
      rw [h ⟨f,hf⟩,eval_zero]
    exact ⟨x,hx⟩
  rintro ⟨x,h₁,h₂⟩
  by_cases h : ∀ p : ↥S, p.val.map w.φ=0
  · exact Or.inl ⟨h,somewhere.mp ⟨x,h₂⟩⟩
  push Not at h
  obtain ⟨p,hp⟩ := h
  exact Or.inr ⟨p,hp,x,h₁ _ p.property,h₁,h₂⟩

def zeros (S : Finset R[X]) (w : Env R) (x : w.K) :=
  S.filter fun p => (p.map w.φ).eval x=0

theorem bits {S T : Finset R[X]} (h : T⊆S) (w : Env R) (x : w.K) :
    zeros S w x=T ↔ Fits T (∏ p∈S \ T, p) w x := by
  have he : (Polynomial.map w.φ (∏ p∈S \ T, p)).eval x≠0 ↔
      ∀ p∈S \ T, (p.map w.φ).eval x≠0 := by
    rw [Polynomial.map_prod,eval_prod,Finset.prod_ne_zero_iff]
  rw [Fits,he]
  constructor
  · intro e
    constructor
    · intro p hp
      exact (mem_filter.mp (show p∈zeros S w x from e.symm ▸ hp)).2
    intro p hp h₀
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
    apply ht
    rw [←e]
    exact mem_filter.mpr ⟨hs,h₀⟩
  rintro ⟨ht,hs⟩
  ext p
  rw [zeros,mem_filter]
  exact ⟨fun hp => Classical.byContradiction fun hn => hs _ (mem_sdiff.mpr ⟨hp.1,hn⟩) hp.2,
    fun hp => ⟨h hp,ht p hp⟩⟩

end Turaudit.QE
