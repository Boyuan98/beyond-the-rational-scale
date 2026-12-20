module

public import Audit.ProjectiveSample

/-! Both realization and the universal assertion about an inverse are transported by formulas over integer coefficients. First verify visibility of the sampled equations and every nonvanishing condition. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Level OrbitRows Separation
open scoped Classical
variable {k n m : ℕ} {K L R S : Type} [Field K] [Field L] [CommRing R] [CommRing S]

def Check (f : Param k n → ℤ) (s : Sample k m R) (A : Maps k R) (t : Fin 117 → R) :=
  Regular A ∧ ∀ i, Open (act A (s i)) ∧
    ∀ j, cleared (Int.castRingHom R ∘ f) (act A (s i)) t j=0

theorem check_iff (f : Param k n → ℤ) (s : Sample k m K) (A : Maps k K) (t : Fin 117 → K) :
    Check f s A t ↔ Solution f s A t := by
  apply and_congr Iff.rfl
  apply forall_congr'
  intro i
  exact and_congr_right fun h => cleared_iff _ h _

theorem Solution.map {f : Param k n → ℤ} {s : Sample k m K} {A : Maps k K} {t : Fin 117 → K}
    (h : Solution f s A t) (g : K →+* L) :
    Solution f (imagesOf g s) (change g A) (g ∘ t) := by
  rw [←check_iff] at h ⊢
  have hf : g ∘ (Int.castRingHom K ∘ f)=Int.castRingHom L ∘ f := by funext i;simp
  refine ⟨regular_map g h.1,?_⟩
  intro i
  have hm : act (change g A) (imagesOf g s i)=send g (act A (s i)) := (act_map ..).symm
  rw [hm]
  refine ⟨open_map g (h.2 i).1,?_⟩
  intro j
  rw [←hf,←cleared_map,(h.2 i).2 j,map_zero]

theorem solution_visible (f : Param k n → ℤ) (s : Sample k m R) (A : Maps k R) (t : Fin 117 → R) :
    QE.Visible (fun w : QE.Env R => Solution f (imagesOf w.φ s) (change w.φ A) (w.φ ∘ t)) := by
  have hr := QE.all fun j => (QE.atom (A j).det).not
  have he := QE.all fun i => (QE.all fun j => (QE.atom (act A (s i) j 2)).not).and
    (QE.all fun j => QE.atom (cleared (Int.castRingHom R ∘ f) (act A (s i)) t j))
  apply (hr.and he).iff
  intro w
  have hf : w.φ ∘ (Int.castRingHom R ∘ f)=Int.castRingHom w.K ∘ f := by funext i;simp
  rw [←check_iff]
  refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun i => ?_)
  · rw [w.φ.map_det]
    exact Iff.rfl
  have hm : act (change w.φ A) (imagesOf w.φ s i)=send w.φ (act A (s i)) := (act_map ..).symm
  rw [hm]
  apply and_congr Iff.rfl
  exact forall_congr' fun j => by rw [cleared_map,hf]

end Turaudit.Projective
