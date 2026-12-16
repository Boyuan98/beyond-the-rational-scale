module

public import Audit.QEFibre

/-! Finiteness of a definable univariate set is itself visible. Its test set includes the actual coefficients of every guard. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {R T : Type} [CommRing R] [CommRing T]  

def Env.restrict (w : Env T) (f : R →+* T) : Env R :=
  ⟨w.K,w.φ.comp f⟩

theorem Visible.pull {Q : Env R → Prop} (h : Visible Q) (f : R →+* T) :
    Visible (fun w : Env T => Q (w.restrict f)) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s.image f,fun _ _ he => hs _ _ fun a ha =>
    he _ (mem_image.mpr ⟨a,ha,rfl⟩)⟩

theorem Env.drop (w : Env R) (x : w.K) :
    (w.adjoin x).restrict Polynomial.C=w := by
  have he : ((w.adjoin x).φ.comp Polynomial.C : R →+* w.K)=w.φ := by
    ext r
    exact DFunLike.congr_fun (w.compose x (RingHom.id R)) r
  unfold restrict
  rw [he]
  rfl

theorem Env.drop_map (w : Env R) (x : w.K) :
    ((w.adjoin x).restrict Polynomial.C).φ=(w.φ : R →+* w.K) := by
  ext r
  exact DFunLike.congr_fun (w.compose x (RingHom.id R)) r

theorem Visible.finite {P : Env R[X] → Prop} (h : Visible P) :
    Visible (finiteAt P) := by
  obtain ⟨S,hs⟩ := h.fibre
  have ht := any (fun f : ↥S =>
    (((vanishes f.val).pull (Polynomial.C : R →+* R[X])).not).and (atom f.val))
  apply (h.and ht.not).exists.not.iff
  intro w
  simp only [Env.drop_map,Env.adjoin_eq]
  constructor
  · intro hm
    apply (exception S w).finite_toSet.subset
    intro x hx
    apply (in_exception S w x).mpr
    by_contra hn
    apply hm
    refine ⟨x,hx,?_⟩
    rintro ⟨p,hp⟩
    exact hn ⟨p.val,p.property,hp⟩
  exact fun hf ⟨x,hx,hno⟩ => by
    obtain ⟨p,hp,hh⟩ := hs w hf x hx
    exact hno ⟨⟨p,hp⟩,hh⟩

theorem Visible.bound {P : Env R[X] → Prop} (h : Visible P) :
    ∃ d : ℕ, ∀ w : Env R, finiteAt P w →
      ∃ T : Finset w.K, T.card≤d ∧ ∀ x, P (w.adjoin x) → x∈T := by
  obtain ⟨S,hs⟩ := h.fibre
  exact ⟨_,fun w hf => ⟨_,exception_card S w,fun x hx => (in_exception S w x).mpr (hs w hf x hx)⟩⟩

end Turaudit.QE
