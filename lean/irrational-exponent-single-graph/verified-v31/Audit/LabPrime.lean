module

public import Audit.LabLaws
public import Audit.AffineSupply
public import Audit.Box
public import Mathlib.FieldTheory.Finite.Extension

/-! Prime ground field model. Congruence, dimension and height obtained from GoodPrime are the only number theoretic inputs here. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LabBuilder
open Finset Module Readout
open scoped Classical
variable {k j p p₀ : ℕ}

theorem seed_prime (hk : 0<k) (hj : 0<j)
    [Fact p.Prime] (hp : GoodPrime k p₀ (period k j) p) :
    Nonempty (Seed k (period k j) (d j) p (ZMod p) (GaloisField p (period k j))) := by
  let L := GaloisField p (period k j)
  let : Fintype L := Fintype.ofFinite _
  have h := GaloisField.finrank p (hj.trans_le (period_ge hk j)).ne'
  have hd : finrank (ZMod p) L ∣ Fintype.card (ZMod p)-1 := by
    rw [h,ZMod.card]
    exact (Nat.modEq_iff_dvd' hp.1.pos).mp hp.2.1.symm
  obtain ⟨g,hg,z,hz,he⟩ := Trace.frob_generator (ZMod p) L hd
  obtain ⟨hlo,hhi,_⟩ := approx_bounds hk hj
  exact ⟨⟨_,Trace.frob_base (ZMod p) L,g,z,hg.trans h,h.symm,hz,he,hlo,hhi,
    scaled_norm k j,((max_lt_iff.mp (max_lt_iff.mp hp.2.2).2).2).le⟩⟩

theorem laboratory (hk : 0<k) (hj : 6≤j)
    (hp : GoodPrime k p₀ (period k j) p) :
    ∃ a : Lab k, CharP a.L p ∧ Fintype.card a.L=p^period k j ∧
      a.t.S.card=p^(period k j-d j)-1 := by
  let : Fact p.Prime := ⟨hp.1⟩
  let L := GaloisField p (period k j)
  let : Fintype L := Fintype.ofFinite _
  obtain ⟨A⟩ := seed_prime hk (by omega : 0<j) hp
  have h₁ : 6≤finrank (ZMod p) L := A.dim ▸ hj.trans (period_ge hk j)
  have h₂ : finrank (ZMod p) L ^ 10 < p := by
    rw [←A.dim]
    exact (max_lt_iff.mp (max_lt_iff.mp hp.2.2).2).1
  obtain ⟨e⟩ := entries A (Box.trace_code (H:=ZMod p) A.s_ne h₁ h₂ A.inputs)
  refine ⟨e.lab,show CharP L p from inferInstance,?_,?_⟩
  · rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p _ (by have := period_ge hk j;omega)
  rw [e.count,ZMod.card]

end Turaudit.LabBuilder
