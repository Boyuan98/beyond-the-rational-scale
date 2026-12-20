module

public import Audit.QEForm
public import Mathlib.Algebra.MvPolynomial.Funext

/-! Uniform passage from generic coefficients to one fixed integral tuple and all sufficiently large characteristics. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset MvPolynomial
open scoped Classical
variable {I K : Type} [Field K]

theorem nonzero_at (f : MvPolynomial I ℤ) (hf : f≠0) :
    ∃ c : I → ℤ, value c f≠0 := by
  by_contra! hn
  apply hf
  apply MvPolynomial.funext
  intro c
  rw [map_zero]
  exact hn c

theorem integer_point (s : Finset (MvPolynomial I ℤ)) :
    ∃ c : I → ℤ, ∀ f∈s, value c f=0 ↔ f=0 := by
  let t := s.erase 0
  obtain ⟨c,hc⟩ := nonzero_at (∏ f ∈ t, f)
    (prod_ne_zero_iff.mpr (fun _ hf => (mem_erase.mp hf).1))
  rw [map_prod,prod_ne_zero_iff] at hc
  refine ⟨c,?_⟩
  intro f hf
  by_cases h : f=0
  · simp [h]
  exact iff_of_false (hc f (mem_erase.mpr ⟨h,hf⟩)) h

theorem large (z : ℤ) (hz : z.natAbs<ringChar K) : (z:K)=0 ↔ z=0 := by
  rw [CharP.intCast_eq_zero_iff K (ringChar K),←Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact ⟨fun h => by_contra fun hn => hz.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h),
    fun e => by rw [e,Int.natAbs_zero];exact dvd_zero _⟩

theorem integral_sieve (s : Finset (MvPolynomial I ℤ)) :
    ∃ (c : I → ℤ) (p : ℕ), ∀ (K : Type) [Field K], p < ringChar K →
      ∀ f∈s, value (Int.castRingHom K ∘ c) f=0 ↔ f=0 := by
  obtain ⟨c,hc⟩ := integer_point s
  refine ⟨c,s.sup (fun f => (value c f).natAbs),?_⟩
  intro K _ hK f hf
  rw [←value_natural]
  exact (large (value c f) ((le_sup hf).trans_lt hK)).trans (hc f hf)

theorem Uniform.specialize {P : Form I} (h : Uniform P)
    [IsAlgClosed K] (x : I → K) (hg : Function.Injective (value x)) (hx : P K x) :
    ∃ (c : I → ℤ) (p : ℕ), ∀ (L : Type) [Field L] [IsAlgClosed L],
      p < ringChar L → P L (Int.castRingHom L ∘ c) := by
  obtain ⟨s,hs⟩ := h.basic
  obtain ⟨c,p,hc⟩ := integral_sieve s
  refine ⟨c,p,?_⟩
  intro L _ _ hL
  apply (hs K L x _ ?_).mp hx
  intro f hf
  exact (map_eq_zero_iff _ hg).trans (hc L hL f hf).symm

end Turaudit.QE
