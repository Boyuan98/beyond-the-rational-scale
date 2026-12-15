import KWZ.Series
import KWZ.Minorant

/-! # There is an odd prime power near every sufficiently large log scale -/
namespace KWZ.Band
open Real Complex MeasureTheory Filter Topology Set
open scoped FourierTransform Real
noncomputable section
variable {b σ R : ℝ} {g : ℝ → ℂ}

def asymptotic (g : ℝ → ℂ) (b y : ℝ) :=
  remainder g b 0 y + (b:ℂ)⁻¹ * mainTerm g 0 y

lemma split_series (hg : Smooth g) (hb : 0 < b) (hs : 0 < σ) (y : ℝ) :
    weighted g b σ y = remainder g b σ y + (b:ℂ)⁻¹ * mainTerm g σ y := by
  rw [weighted,remainder,← pole_identity hg hs,← integral_const_mul,
    ← integral_add (rem_int hg hb hs.le y) ((pole_int hg hs y).const_mul _)]
  apply integral_congr_ae
  filter_upwards with u
  rw [series_decomp hb hs,add_mul,mul_assoc]

lemma weighted_zero (hg : Smooth g) (hb : 0 < b) (y : ℝ) :
    Tendsto (fun σ => weighted g b σ y) (𝓝[>] 0) (𝓝 (asymptotic g b y)) := by
  apply ((rem_zero hg hb y).add ((main_zero hg y).const_mul (b:ℂ)⁻¹)).congr'
  filter_upwards [self_mem_nhdsWithin] with σ hs
  exact (split_series hg hb hs y).symm

lemma positive_mass (h : Test g R) (hb : 0 < b) :
    ∀ᶠ y in atTop, ∃ σ : ℝ, 0 < σ ∧ 0 < (weighted g b σ y).re := by
  have ht : Tendsto (asymptotic g b) atTop (𝓝 ((b:ℂ)⁻¹ * g 0)) := by
    simpa only [zero_add] using (rem_limit b g).add ((main_limit h.toSmooth).const_mul (b:ℂ)⁻¹)
  have hp : 0 < ((b:ℂ)⁻¹ * g 0).re := by
    rw [← ofReal_inv,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact mul_pos (inv_pos.mpr hb) h.center
  filter_upwards [((Complex.continuous_re.tendsto _).comp ht).eventually (Ioi_mem_nhds hp)] with y hy
  exact ((show ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ from self_mem_nhdsWithin).and
    (((Complex.continuous_re.tendsto _).comp (weighted_zero h.toSmooth hb y)).eventually (Ioi_mem_nhds hy))).exists

lemma weight_spec {n : ℕ} (h : weight n ≠ 0) : IsPrimePow n ∧ Odd n := by
  unfold weight ArithmeticFunction.vonMangoldt.residueClass at h
  have h1 : (n : ZMod 2) = 1 := by
    by_contra he
    exact h (indicator_of_notMem (show n ∉ {m : ℕ | (m:ZMod 2) = 1} from he) _)
  rw [indicator_of_mem (show n ∈ {m : ℕ | (m:ZMod 2) = 1} from h1)] at h
  refine ⟨ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h,Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp ?_)⟩
  intro hd
  exact one_ne_zero (h1.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))

theorem in_band (h : Test g R) (hb : 0 < b) :
    ∀ᶠ y in atTop, ∃ n : ℕ, IsPrimePow n ∧ Odd n ∧ |b*Real.log n - y| < R := by
  filter_upwards [positive_mass h hb] with y hy
  obtain ⟨σ,hs,hpos⟩ := hy
  have hh := expansion h.toSmooth hb hs y
  rw [← hh.tsum_eq,Complex.re_tsum hh.summable] at hpos
  by_contra! hn
  apply hpos.not_ge
  apply tsum_nonpos
  intro n
  rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  by_cases hw : weight n = 0
  · simp [amp,hw]
  have hx := weight_spec hw
  exact mul_nonpos_of_nonneg_of_nonpos (amp_nn _ _ _) (h.sign _ (hn n hx.1 hx.2))

end
end KWZ.Band
