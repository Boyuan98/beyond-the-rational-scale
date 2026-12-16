module

public import Audit.LabPrime

/-! The same local table laws with an arbitrary prime power ground field. The separation code uses the absolute dimension s*r. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LabBuilder
open Finset Module Readout
open scoped Classical
variable {k j r p p₀ : ℕ}

theorem laboratory_power (hk : 0<k) (hj : 6≤j)
    (hp : Aux.GoodPower k p₀ (period k j) r p) :
    ∃ a : Lab k, CharP a.L p ∧ Fintype.card a.L=(p^r)^period k j ∧
      a.t.S.card=(p^r)^(period k j-d j)-1 := by
  let : Fact p.Prime := ⟨hp.2.1⟩
  let s := period k j
  have hs : 6≤s := hj.trans (period_ge hk j)
  let : NeZero s := ⟨by omega⟩
  let H := GaloisField p r
  let L := FiniteField.Extension H p s
  let : Fintype H := Fintype.ofFinite _
  let : Fintype L := Fintype.ofFinite _
  let : CharP L p := charP_of_injective_algebraMap (algebraMap H L).injective p
  have h : finrank H L=s := FiniteField.finrank_extension H p s
  have hH : Fintype.card H=p^r := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card p r hp.1.ne'
  have hd : finrank H L ∣ Fintype.card H-1 := by
    rw [h,hH]
    exact (Nat.modEq_iff_dvd' (pow_pos hp.2.1.pos r)).mp hp.2.2.1.symm
  obtain ⟨g,hg,z,hz,he⟩ := Trace.frob_generator H L hd
  obtain ⟨hlo,hhi,_⟩ := approx_bounds hk (by omega : 0<j)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (max_lt_iff.mp hp.2.2.2).2
  have hsr := Nat.le_mul_of_pos_right s hp.1
  let A : Seed k s (d j) p H L :=
    ⟨_,Trace.frob_base H L,g,z,hg.trans h,h.symm,hz,he,hlo,hhi,scaled_norm k j,
      (Nat.mul_le_mul_left (coeff k) (Nat.pow_le_pow_left hsr 2)).trans h₂.le⟩
  have ha : finrank (ZMod p) L=s*r := by
    rw [← Module.finrank_mul_finrank (ZMod p) H L,h,GaloisField.finrank p hp.1.ne',mul_comm]
  obtain ⟨e⟩ := entries A (Box.trace_code (H:=H) A.s_ne
    (by rw [ha];exact hs.trans hsr) (by rw [ha];exact h₁) A.inputs)
  refine ⟨e.lab,show CharP L p from inferInstance,?_,?_⟩
  · change Fintype.card L=_
    rw [Module.card_eq_pow_finrank (K:=H),h,hH]
  rw [e.count,hH]

end Turaudit.LabBuilder
