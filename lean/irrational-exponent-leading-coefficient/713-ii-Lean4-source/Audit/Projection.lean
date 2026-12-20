module

public import Audit.RecoverDegree

/-! Image of σ−1 and the short projection test, without any
assumption that all eigenvalues of σ are present. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Trace
open LinearMap Module

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {σ : L ≃ₐ[F] L}

def FixedBase (σ : L ≃ₐ[F] L) := ∀ x : L, σ x = x → ∃ a : F, algebraMap F L a = x

variable [FiniteDimensional F L] [Algebra.IsSeparable F L]

theorem image_trace (hf : FixedBase σ) :
    LinearMap.range (σ.toLinearMap - LinearMap.id) = LinearMap.ker (Algebra.trace F L) := by
  let D := σ.toLinearMap - LinearMap.id
  have hsub : LinearMap.range D ≤ LinearMap.ker (Algebra.trace F L) := by
    rintro _ ⟨y,rfl⟩
    rw [mem_ker]
    change Algebra.trace F L (σ y-y) = 0
    rw [map_sub, Algebra.trace_eq_of_algEquiv,sub_self]
  have hker : LinearMap.ker D ≤ LinearMap.range (Algebra.linearMap F L) := by
    intro x hx
    rw [mem_ker] at hx
    change σ x - x = 0 at hx
    obtain ⟨a,ha⟩ := hf x (sub_eq_zero.mp hx)
    exact ⟨a,ha⟩
  have h1 := (Submodule.finrank_mono hker).trans (finrank_range_le (Algebra.linearMap F L))
  rw [finrank_self] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker (Algebra.trace F L)
  rw [range_eq_top.mpr (Algebra.trace_surjective F L),finrank_top,finrank_self] at h2
  have h3 := LinearMap.finrank_range_add_finrank_ker D
  apply Submodule.eq_of_le_of_finrank_eq hsub
  have h4 := Submodule.finrank_mono hsub
  omega

theorem trace_zero_iff (hf : FixedBase σ) (x : L) :
    Algebra.trace F L x = 0 ↔ ∃ y : L, σ y - y = x := by
  rw [← mem_ker,← image_trace hf]
  rfl

theorem characteristic (hf : FixedBase σ) (h : ¬ ∃ y : L, σ y - y = 1) :
    (finrank F L : F) ≠ 0 := by
  intro he; apply h
  apply (trace_zero_iff hf 1).mp
  have hh := Algebra.trace_algebraMap (R:=F) (S:=L) 1
  simpa only [map_one,nsmul_eq_mul,he,zero_mul] using hh

omit [Algebra.IsSeparable F L] [FiniteDimensional F L] in
theorem mean_base (hn : (finrank F L : F) ≠ 0) (a : F) :
    meanTrace F (algebraMap F L a) = a := by
  simp only [meanTrace,LinearMap.smul_apply,smul_eq_mul,Algebra.trace_algebraMap,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]

theorem mean_zero_iff (hf : FixedBase σ) (hn : (finrank F L : F) ≠ 0) (x : L) :
    meanTrace F x = 0 ↔ ∃ y : L, σ y - y = x := by
  rw [← trace_zero_iff hf x]
  simp [meanTrace,hn]

/-- Scaling by a nonzero eigenvector identifies the projection with
the normalized trace. Here v and y are names in a bounded test. -/
theorem project (hf : FixedBase σ) (hn : (finrank F L : F) ≠ 0)
    {g : F} (hg : g ≠ 0) {z : L} (hz : z ≠ 0)
    (heig : σ z = algebraMap F L g*z) (x v : L) :
    (σ v = algebraMap F L g*v ∧ ∃ y : L, x-v = σ y - algebraMap F L g*y) ↔
      v = z * algebraMap F L (meanTrace F (x/z)) := by
  have hg' : algebraMap F L g ≠ 0 := (map_ne_zero_iff _ (algebraMap F L).injective).mpr hg
  have shift : ∀ y : L, σ (algebraMap F L g*y/z) - algebraMap F L g*y/z =
      (σ y - algebraMap F L g*y)/z := by
    intro y
    rw [map_div₀,map_mul,σ.commutes,heig]
    field_simp
  constructor
  · rintro ⟨hv,y,hy⟩
    have hfix : σ (v/z) = v/z := by rw [map_div₀,hv,heig]; field_simp
    obtain ⟨a,ha⟩ := hf _ hfix
    have ht : meanTrace F ((x-v)/z) = 0 :=
      (mean_zero_iff hf hn _).mpr ⟨_,(shift y).trans (congrArg (· / z) hy.symm)⟩
    rw [sub_div,map_sub,← ha,mean_base hn,sub_eq_zero] at ht
    rw [ht,ha,mul_div_cancel₀ _ hz]
  · intro hv
    constructor
    · rw [hv,map_mul,heig,σ.commutes,mul_assoc]
    have hzero : meanTrace F ((x-v)/z) = 0 := by
      rw [sub_div,map_sub,hv,mul_div_cancel_left₀ _ hz,mean_base hn,sub_self]
    obtain ⟨y,hy⟩ := (mean_zero_iff hf hn _).mp hzero
    let y' := z*y/algebraMap F L g
    have he : algebraMap F L g * y' / z = y := by unfold y';field_simp
    have hshift := shift y'
    rw [he,hy] at hshift
    exact ⟨y',div_left_inj₀ hz |>.mp hshift⟩

end Turaudit.Trace
