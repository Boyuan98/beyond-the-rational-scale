module

public import Audit.RateSaving
public import Audit.RateExtract

/-! Failure of a strict polynomial saving gives one increasing sequence with a common lower rate. A strict saving controls the logarithmic limsup including zero counts. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PowScale
open Filter Real Topology
open scoped Classical
variable {b : Base} {u v w : ℕ → ℕ} {a c d : ℝ} {j : ℕ}

theorem extract_without_saving (h : ¬Saving b u a) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), LowerRate (b.sub hφ) (u ∘ φ) a := by
  let e : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh (j : ℕ) : ∃ᶠ i in atTop, b.N i^(a-e j) ≤ (u i:ℝ) := by
    by_contra! hn
    have hp : 0<e j := by unfold e; positivity
    apply h
    refine ⟨_,sub_lt_self a hp,⟨nat_bound (fun ε he => ?_)⟩⟩
    filter_upwards [b.one,hn] with i hi hu
    exact hu.le.trans (rpow_le_rpow_of_exponent_le hi (le_add_of_nonneg_right he.le))
  obtain ⟨φ,hφ,hc⟩ := extraction_forall_of_frequently hh
  refine ⟨φ,hφ,⟨fun ε he => ?_⟩⟩
  filter_upwards [hφ.tendsto_atTop.eventually b.one,ht.eventually (gt_mem_nhds he)]
    with i hi hj
  exact (rpow_le_rpow_of_exponent_le hi (sub_le_sub_left hj.le a)).trans (hc i)

theorem Saving.limsup (h : Saving b u a) (ha : 0<a) :
    Filter.limsup (fun i => logb (b.N i) (1+(u i:ℝ))) atTop < a := by
  have hc := ((fixedUpper b 1).save ha).sum h
  obtain ⟨d,hd,hu⟩ := hc
  obtain ⟨c,hc,hc'⟩ := exists_between hd
  apply lt_of_le_of_lt _ hc'
  apply limsup_le_of_le
  · apply isCoboundedUnder_le_of_eventually_le (atTop : Filter ℕ) (x:=(0:ℝ))
    filter_upwards [b.large.eventually (eventually_gt_atTop 1)] with i hi
    exact logb_nonneg hi (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · filter_upwards [b.large.eventually (eventually_gt_atTop 1),hu.est.strict hc] with i hi hx
    apply (logb_le_iff_le_rpow hi (by positivity)).mpr
    simpa only [Nat.cast_add,Nat.cast_one] using hx

end Turaudit.PowScale
