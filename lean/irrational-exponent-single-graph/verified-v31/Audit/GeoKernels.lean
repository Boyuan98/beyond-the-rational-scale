module

public import Audit.FillHost

/-! Count simultaneous zeros on the whole vector space, including zero. Two different lines impose two independent scalar conditions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.GeoMix
open SimpleGraph Finset PG Module
open scoped Classical
variable {K V P L U : Type*} [Field K] [AddCommGroup V] [Module K V] {r : Reps K V P L}

theorem separate (r : Reps K V P L) {i j : L} (hn : i≠j) :
    ∃ v, r.ln i v=0 ∧ r.ln j v≠0 := by
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_ne_zero (r.ln0 i) 1
  by_contra! h
  apply hn.symm
  apply r.ln_inj j i (r.ln j x)
  ext y
  have hh := h (y - r.ln i y • x) (by simp [hx])
  simp only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hh
  simpa [mul_comm] using hh

theorem simultaneous (r : Reps K V P L) {i j : L} (hn : i≠j) :
    Function.Surjective ((r.ln i).prod (r.ln j)) := by
  obtain ⟨u,hu,h₁⟩ := separate r hn.symm
  obtain ⟨v,hv,h₂⟩ := separate r hn
  rintro ⟨a,b⟩
  refine ⟨(a/r.ln i u) • u + (b/r.ln j v) • v,?_⟩
  ext <;> simp [hu,hv,h₁,h₂]

variable [Fintype K] [FiniteDimensional K V] [Fintype V]
    [AddCommGroup U] [Module K U]

theorem zeros (f : V →ₗ[K] U) (hf : Function.Surjective f)
    (hd : finrank K V=3) :
    (∑ v : V, if f v=0 then (1:ℝ) else 0) =
      (Fintype.card K:ℝ)^(3-finrank K U) := by
  have hk := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,hd] at hk
  have he : finrank K ↥f.ker=3-finrank K U := by omega
  let : Fintype ↥f.ker := Fintype.ofFinite _
  have hc : Fintype.card ↥f.ker=Fintype.card K^(3-finrank K U) := by
    rw [card_eq_pow_finrank (K:=K),he]
  have hh : Fintype.card ↥f.ker= #(univ.filter fun v => f v=0) :=
    (Fintype.card_congr (show ↥f.ker ≃ {v // f v=0} from Equiv.refl _)).trans
      (Fintype.card_subtype (fun v => f v=0))
  rw [sum_boole,← hh,hc,Nat.cast_pow]

end Turaudit.GeoMix
