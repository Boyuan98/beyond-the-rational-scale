module

public import Audit.QEEquation

/-! Separate three exhaustive cases for the pivot. Its leading coefficient may drop. If it survives, either it divides every remaining equation or some nonzero remainder is a lower-degree pivot. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {R : Type} [CommRing R] {f p q : R[X]}
variable {S : Finset R[X]}

def Fits (S : Finset R[X]) (q : R[X]) (w : Env R) (x : w.K) :=
  (∀ p∈S, (p.map w.φ).eval x=0) ∧ (q.map w.φ).eval x≠0

def Pivot (S : Finset R[X]) (q f : R[X]) (w : Env R) :=
  f.map w.φ≠0 ∧ ∃ x, (f.map w.φ).eval x=0 ∧ Fits S q w x

theorem branch (hf : 0<f.natDegree) (w : Env R) (q : R[X]) :
    Pivot S q f w ↔
      (w.φ f.leadingCoeff=0 ∧ Pivot S q f.eraseLead w) ∨
      ((w.φ f.leadingCoeff≠0 ∧ ∃ x, (f.map w.φ).eval x=0 ∧ (q.map w.φ).eval x≠0) ∧
        ∀ p : ↥S, (rem hf p.val).map w.φ=0) ∨
      (w.φ f.leadingCoeff≠0 ∧ ∃ p : ↥S, Pivot (insert f S) q (rem hf p.val) w) := by
  by_cases hl : w.φ f.leadingCoeff=0
  · simp [hl,Pivot,erase hl]
  have hd := natDegree_map_of_leadingCoeff_ne_zero w.φ hl
  have hn : f.map w.φ≠0 := fun e => hf.ne' (by rw [←hd,e,natDegree_zero])
  constructor
  · rintro ⟨_,x,hx,hs,hq⟩
    right
    by_cases ha : ∀ p : ↥S, (rem hf p.val).map w.φ=0
    · exact Or.inl ⟨⟨hl,x,hx,hq⟩,ha⟩
    push Not at ha
    obtain ⟨p,hp⟩ := ha
    refine Or.inr ⟨hl,p,hp,x,(root_iff w hl hf p.val hx).mp (hs _ p.property),?_,hq⟩
    intro r hr
    rcases mem_insert.mp hr with rfl|h
    · exact hx
    exact hs _ h
  rintro (⟨h,_⟩|⟨⟨_,x,hx,hq⟩,hs⟩|⟨_,p,_,x,_,hs,hq⟩)
  · exact (hl h).elim
  · refine ⟨hn,x,hx,fun p hp => ?_,hq⟩
    apply (root_iff w hl hf p hx).mpr
    rw [hs ⟨p,hp⟩,eval_zero]
  exact ⟨hn,x,hs _ (mem_insert_self _ _),fun r hr => hs r (mem_insert_of_mem hr),hq⟩

end Turaudit.QE
