import KWZ.MainTerm
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! # The odd von Mangoldt series on the right half-plane -/
namespace KWZ.Band
open Real Complex MeasureTheory Filter Topology Set ArithmeticFunction.vonMangoldt
open scoped FourierTransform Real
noncomputable section

def weight := residueClass (1 : ZMod 2)
def series := LSeries (fun n => (weight n:ℂ))
def regular := LFunctionResidueClassAux (1 : ZMod 2)

def point (b σ u : ℝ) : ℂ := 1 + b * line σ u

lemma point_re (b σ u : ℝ) : (point b σ u).re = 1 + b*σ := by
  rw [point,add_re,one_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,line_re]

variable {b σ : ℝ} {g : ℝ → ℂ}

lemma series_decomp (hb : 0 < b) (hs : 0 < σ) (u : ℝ) :
    series (point b σ u) = regular (point b σ u) + (b:ℂ)⁻¹ * (1 / line σ u) := by
  have hh : 1 < (point b σ u).re := by rw [point_re];simp [mul_pos hb hs]
  have h := eqOn_LFunctionResidueClassAux (isUnit_one (M := ZMod 2))
    (show point b σ u ∈ {s : ℂ | 1 < s.re} from hh)
  rw [regular,h]
  simp only [series,weight,point,Nat.totient_prime Nat.prime_two,show 2-1=1 by decide,
    Nat.cast_one,inv_one,add_sub_cancel_left,one_div,mul_inv]
  ring

lemma regular_cont (hb : 0 < b) :
    ContinuousOn (fun p : ℝ × ℝ => regular (point b p.1 p.2)) (Ici 0 ×ˢ univ) := by
  refine (continuousOn_LFunctionResidueClassAux (1 : ZMod 2)).comp
    (f := fun p : ℝ × ℝ => point b p.1 p.2) (by unfold point line;fun_prop) ?_
  intro p hp
  change 1 ≤ (point b p.1 p.2).re
  rw [point_re]
  exact le_add_of_nonneg_right (mul_nonneg hb.le hp.1)

lemma regular_at (hb : 0 < b) (hs : 0 ≤ σ) :
    Continuous (fun u => regular (point b σ u)) :=
  (regular_cont hb).comp_continuous (f := fun u => (σ,u)) (by fun_prop)
    (fun _ => ⟨hs,mem_univ _⟩)

def remainder (g : ℝ → ℂ) (b σ y : ℝ) :=
  ∫ u, regular (point b σ u) * modulate (-y) g u

lemma rem_zero (hg : Smooth g) (hb : 0 < b) (y : ℝ) :
    Tendsto (fun σ => remainder g b σ y) (𝓝[>] 0) (𝓝 (remainder g b 0 y)) := by
  obtain ⟨s,hs,hs'⟩ := exists_compact_iff_hasCompactSupport.mpr hg.compact
  have hc : ContinuousOn (fun σ => remainder g b σ y) (Ici 0) := by
    apply continuousOn_integral_of_compact_support (f := fun σ u =>
      regular (point b σ u) * modulate (-y) g u) hs
    · exact (regular_cont hb).mul
        (((wave_cont _).mul hg.diff.continuous).comp continuous_snd).continuousOn
    · intro σ x _ hx
      simp only [modulate,hs' x hx,mul_zero]
  exact (hc 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self

lemma rem_limit (b : ℝ) (g : ℝ → ℂ) :
    Tendsto (remainder g b 0) atTop (𝓝 0) := by
  let f := fun u => regular (point b 0 u) * g u
  have h := ((Real.zero_at_infty_fourierIntegral f).mono_left atBot_le_cocompact).comp
    tendsto_neg_atTop_atBot
  apply h.congr'
  filter_upwards with y
  change 𝓕 f (-y) = _
  rw [ft,remainder]
  apply integral_congr_ae
  filter_upwards with u
  unfold f modulate
  ring

lemma rem_int (hg : Smooth g) (hb : 0 < b) (hs : 0 ≤ σ) (y : ℝ) :
    Integrable (fun u => regular (point b σ u) * modulate (-y) g u) :=
  ((regular_at hb hs).mul ((wave_cont _).mul hg.diff.continuous)).integrable_of_hasCompactSupport
    (hg.compact.mul_left.mul_left)

end
end KWZ.Band
