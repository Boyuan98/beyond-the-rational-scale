module

public import Audit.ReadoutTraces

/-! Supply the hypotheses of the interpolation and trace argument in exactly the recovered fixed field. Both the group order and the target index are internal integers. -/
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
variable [Fintype L]

omit [Fintype L] in
include hc hb in
theorem z_out (c : fix t.σ) : algebraMap (fix t.σ) L c≠t.h.z := by
  intro e
  have he : t.σ t.h.z=t.h.z := by rw [←e];exact c.property
  exact gne hc hb (mul_right_cancel₀ (zne hc hb)
    ((z_eigen hc hb).symm.trans (he.trans (one_mul _).symm)))

include hc hb in
theorem z_power : ∃ c : fix t.σ,
    t.h.z^Fintype.card (Spectrum t.σ)=algebraMap (fix t.σ) L c := by
  have he : t.h.g^Fintype.card (Spectrum t.σ)=1 := by
    rw [←show root t.σ (generator hc hb)=t.h.g from rfl,←map_pow,←full_order hc hb,pow_orderOf_eq_one,map_one]
  have hi : t.σ (t.h.z^Fintype.card (Spectrum t.σ))=t.h.z^Fintype.card (Spectrum t.σ) :=
    by rw [map_pow,z_eigen hc hb,mul_pow,he,one_mul]
  exact ⟨⟨_,hi⟩,rfl⟩

def list (hc : Accepts k t b) (hb : 1000≤b) (i : Fin (Fintype.card (Spectrum t.σ))) :
    fix t.σ :=
  ((generator hc hb)^(i:ℕ)).val.val

theorem list_inj : Function.Injective (list hc hb) := by
  intro i j he
  apply Fin.ext
  have hi : i.val<orderOf (generator hc hb) := by rw [full_order];exact i.isLt
  have hj : j.val<orderOf (generator hc hb) := by rw [full_order];exact j.isLt
  exact pow_injOn_Iio_orderOf hi hj (Subtype.ext (Units.ext he))

theorem list_ne (i : Fin (Fintype.card (Spectrum t.σ))) : list hc hb i ≠ 0 :=
  ((generator hc hb)^(i:ℕ)).val.ne_zero

theorem list_spaces (i : Fin (Fintype.card (Spectrum t.σ))) :
    ∃ y : L, y≠0 ∧ over_fix t.σ y=algebraMap (fix t.σ) L (list hc hb i)*y :=
  ((generator hc hb)^(i:ℕ)).property

theorem list_missing {d : ℕ} (hd : d<Fintype.card (Spectrum t.σ))
    (ht : (generator hc hb)^d=dest hc hb) (x : L) (hx : x∈t.S)
    (i : Fin (Fintype.card (Spectrum t.σ))) (hi : i.val<d) :
    ∃ y : L, x=over_fix t.σ y - algebraMap (fix t.σ) L (list hc hb i)*y := by
  obtain ⟨y,hy⟩ := (low_index hc hb hx hd ht hi).2
  rw [sub_zero] at hy
  exact ⟨y,hy⟩

theorem pell_base {d : ℕ} (hs : required k≤b) (he : number hc hb (dest hc hb)=(d:L)) :
    (C k:fix t.σ)^2*(d:fix t.σ)^2=2*(Fintype.card (Spectrum t.σ):fix t.σ)^2+(C k:fix t.σ)^2 := by
  have hp := pell hc hb hs
  rw [he,count_eq] at hp
  apply (algebraMap (fix t.σ) L).injective
  simp only [map_add,map_mul,map_pow,map_natCast,map_ofNat]
  exact hp

end Turaudit.Readout
