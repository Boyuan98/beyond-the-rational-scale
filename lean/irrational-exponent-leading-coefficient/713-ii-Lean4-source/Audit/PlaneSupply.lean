module

public import Audit.PlaneAbundance

/-! Concrete model supply for both the original prime choice and the optional enlarged prime power class. Both constructions take place inside the same prior classOf Y. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PlaneModel
open Finset Module Catalog Vectors Matrix SimpleGraph
open scoped Classical
variable {k j p r p₀ : ℕ} {Y : Condition k} (h : Abundant Y p₀) (hk : Admissible k)
include h hk

theorem Abundant.prime (hj : 6≤j) (hp : GoodPrime k p₀ (period k j) p) :
    Affine.Realises (models (classOf Y)) k j p := by
  have hw : 240≤k := by have := hk.1;omega
  obtain ⟨a,hc,hl,hs⟩ := LabBuilder.laboratory (by omega : 0<k) hj hp
  obtain ⟨T,rfl⟩ := extend hk.2.1 (by omega) hp.1 a
  exact h.take T hp.1 (max_lt_iff.mp hp.2.2).1 hc
    (by omega) (by omega : 0<j) hp.1.two_le hl hs

theorem Abundant.power (hj : 6≤j) (hp : Aux.GoodPower k p₀ (period k j) r p) :
    Affine.Realises (models (classOf Y)) k j (p^r) := by
  have hw : 240≤k := by have := hk.1;omega
  obtain ⟨a,hc,hl,hs⟩ := LabBuilder.laboratory_power (by omega : 0<k) hj hp
  obtain ⟨T,rfl⟩ := extend hk.2.1 (by omega) hp.2.1 a
  exact h.take T hp.2.1 (max_lt_iff.mp hp.2.2.2).1 hc
    (by omega) (by omega : 0<j) (hp.2.1.two_le.trans (Nat.le_self_pow hp.1.ne' p)) hl hs

theorem Abundant.supply :
    Supply (models (classOf Y)) k 6 p₀ (1/8) :=
  Affine.supply (by have := hk.1;omega) (by decide) (fun _ hj _ hp => h.prime hk hj hp)

theorem Abundant.extended :
    Aux.ExtendedSupply (models (classOf Y)) k 6 p₀ (1/8) :=
  Affine.extended (by have := hk.1;omega) (by decide)
    (fun _ hj _ _ hp => h.power hk hj hp)

end Turaudit.PlaneModel
