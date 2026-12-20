module

public import Audit.CodeSize
public import Audit.Conjugates

/-! The numerical and field-theoretic conclusion of §3.3 from local test
outputs. Supplying these outputs from the actual consistency hypotheses
is NOT part of this theorem. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Trace
open Module Real
variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
  [FiniteDimensional F L] [Fintype L] [Algebra.IsSeparable F L]

theorem exponent_count {k s d h p m x : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hd' : d < s) (h0 : 1 ≤ h) (hm : m = h^s)
    (hp : (10*(C k)^2+10)*s^2 ≤ p)
    (hcong : (C k)^2*d^2 ≡ 2*s^2+(C k)^2 [MOD p])
    (hx : x ≤ h^(s-d)) : (x:ℝ) ≤ (m:ℝ)^(1-xi k) := by
  have hu : (0:ℝ) < d := by exact_mod_cast hd
  have hv : (0:ℝ) < s := by exact_mod_cast hd.trans hd'
  have hc : (0:ℝ) < C k := by exact_mod_cast C_pos hk
  have he := (norm_error hc hu hv (by exact_mod_cast lift_norm hd' hp hcong)).2.1
  change 0 < (d:ℝ)/s-xi k at he
  have he' := (lt_div_iff₀ hv).mp (sub_pos.mp he)
  have hh : (1:ℝ) ≤ h := by exact_mod_cast h0
  apply le_trans (by exact_mod_cast hx : (x:ℝ) ≤ (h:ℝ)^(s-d))
  rw [hm,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),← Real.rpow_natCast,
    Nat.cast_sub hd'.le]
  exact Real.rpow_le_rpow_of_exponent_le hh (by linarith)

/-- Each λ is represented by a base-field value g i and a nonzero eigenvector z i.
A second eigenvector Z gives the trace denominator. -/
theorem after_tests {k s d p : ℕ} [CharP F p] {σ : L ≃ₐ[F] L}
    {S : Finset L} {g : Fin s → F} {z : Fin s → L} {Z : L} {c : F}
    (hk : 0 < k) (hd : 0 < d) (hd' : d < s)
    (hf : FixedBase σ) (h1 : ¬ ∃ y : L, σ y-y = 1)
    (hdiv : s ∣ finrank F L) (hg : Function.Injective g) (hg0 : ∀ i, g i ≠ 0)
    (hz : ∀ i, z i ≠ 0) (heig : ∀ i, σ (z i) = algebraMap F L (g i)*z i)
    (hp : (10*(C k)^2+10)*s^2 ≤ p)
    (hPell : (C k:F)^2*(d:F)^2 = 2*(s:F)^2+(C k:F)^2)
    (hcode : SeparatedCode (meanTrace F) S)
    (hsize : (Fintype.card L:ℝ)^(9/10:ℝ) ≤ S.card)
    (hZ : ∀ b : F, algebraMap F L b ≠ Z) (hc : Z^s = algebraMap F L c)
    (hrow : ∀ x ∈ S, (∀ b : F, algebraMap F L b ≠ x) ∧ ∃ u v : L, Identity F x Z u v)
    (hkern : ∀ x ∈ S, ∀ i : Fin s, i.val < d →
      ∃ y : L, x = σ y - algebraMap F L (g i) * y) :
    s = finrank F L ∧ (S.card:ℝ) ≤ (Fintype.card L:ℝ)^(1-xi k) := by
  have hs := hd.trans hd'
  have hA := characteristic hf h1
  obtain ⟨hev,hbig⟩ := evaluation_input _ hcode (field_large F hk hs hp) hsize
  have hle := Nat.le_of_dvd (finrank_pos (R:=F) (M:=L)) hdiv
  have he := full_degree hs hdiv hA hZ hc (by omega) hbig hrow
  have hinj := coordinates_inj he hA hg hg0 hz heig
  have hvanish : ∀ x ∈ S, ∀ i : Fin s, i.val < d → coord F z x i = 0 := by
    intro x hx i hi
    obtain ⟨y,hy⟩ := hkern x hx i hi
    have hh := (project hf hA (hg0 i) (hz i) (heig i) x 0).mp
      ⟨by simp, ⟨y,by simpa only [sub_zero] using hy⟩⟩
    have hz' := (mul_eq_zero.mp hh.symm).resolve_left (hz i)
    exact (algebraMap F L).injective (hz'.trans (map_zero _).symm)
  have hmod : (C k)^2*d^2 ≡ 2*s^2+(C k)^2 [MOD p] := by
    apply (CharP.natCast_eq_natCast F p).mp
    push_cast
    exact hPell
  refine ⟨he,exponent_count hk hd hd' Fintype.card_pos ?_ hp hmod (tail_card hinj hvanish)⟩
  rw [he,Module.card_eq_pow_finrank (K:=F)]

end Turaudit.Trace
