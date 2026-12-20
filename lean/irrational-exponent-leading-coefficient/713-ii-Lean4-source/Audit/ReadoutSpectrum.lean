module

public import Audit.ReadoutHeader

/-! Identify the spectrum with the actual visible subgroup of the multiplicative group of the fixed field. Nonvanishing of the order uses divisibility, without assuming full splitting. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Readout
open Finset Local Module
open scoped Classical
variable {L : Type} [Field L] {k b n : ℕ} {σ : L ≃+* L} {g z x y u v : L}
variable {t : Table L}
variable (hc : Accepts k t b) (hb : 1000≤b)
open PlaneField

abbrev Spectrum (σ : L ≃+* L) := ↥(Trace.visible (over_fix σ))

def root (σ : L ≃+* L) : Spectrum σ →* L where
  toFun x := algebraMap (fix σ) L (x.val.val)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem root_inj (σ : L ≃+* L) : Function.Injective (root σ) :=
  fun _ _ he => Subtype.ext (Units.ext ((algebraMap (fix σ) L).injective he))

theorem root_eigen (a : Spectrum σ) : Eigen σ (root σ a) :=
  ⟨a.val.val.property,a.property⟩

theorem root_ne (a : Spectrum σ) : root σ a≠0 := (root_eigen a).ne

theorem root_inv (a : Spectrum σ) : root σ (a⁻¹)=(root σ a)⁻¹ := by
  apply mul_left_cancel₀ (root_ne a)
  rw [←map_mul,mul_inv_cancel,map_one,mul_inv_cancel₀ (root_ne a)]

theorem root_div (a b : Spectrum σ) : root σ (a/b)=root σ a/root σ b := by
  rw [div_eq_mul_inv,map_mul,root_inv,div_eq_mul_inv]

def lift (he : Eigen σ g) : Spectrum σ :=
  let c : fix σ := ⟨g,he.1⟩
  let h : c≠0 := fun e => he.ne (congrArg Subtype.val e)
  ⟨Units.mk0 c h,he.2⟩

theorem root_lift (he : Eigen σ g) : root σ (lift he)=g := rfl

variable [Fintype L]

theorem transfer_card {X : Type} {i j : Fintype X} {s : ℕ} (h : @Fintype.card X i ∣ s) :
    @Fintype.card X j ∣ s := by
  cases Subsingleton.elim i j
  exact h

theorem size_dvd (σ : L ≃+* L) : Fintype.card (Spectrum σ) ∣ finrank (fix σ) L := by
  exact transfer_card (Trace.visible_dvd (over_fix_base σ))

theorem dimension_ne (hr : ¬∃ y, σ y-y=1) : (finrank (fix σ) L : fix σ)≠0 :=
  Trace.characteristic (over_fix_base σ) hr

theorem spectrum_ne (hr : ¬∃ y, σ y-y=1) : (Fintype.card (Spectrum σ) : L)≠0 := by
  obtain ⟨i,hi⟩ := size_dvd σ
  have he := (map_ne_zero_iff _ (algebraMap (fix σ) L).injective).mpr (dimension_ne hr)
  rw [map_natCast,hi,Nat.cast_mul] at he
  exact left_ne_zero_of_mul he

def average (σ : L ≃+* L) (x : L) :=
  algebraMap (fix σ) L (Trace.meanTrace (fix σ) x)

theorem projection (hr : ¬∃ y, σ y-y=1) (he : Eigen σ g)
    (hz : z≠0) (hi : σ z=g*z) (x : L) : Proj σ g x (z*average σ (x/z)) :=
  (Trace.project (over_fix_base σ) (dimension_ne hr) (lift he).val.ne_zero
    hz hi x (z*average σ (x/z))).mpr rfl

theorem average_proj (hr : ¬∃ y, σ y-y=1) (x : L) : Proj σ 1 x (average σ x) := by
  have h : Eigen σ 1 := ⟨map_one _,1,one_ne_zero,by simp⟩
  simpa using projection hr h one_ne_zero (by simp) x

end Turaudit.Readout
