module

public import Audit.MassSides

/-! A falsifying instance at one parameter, chosen after the incidence relation and every graph-dependent constant have been fixed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Mass
open Finset SimpleGraph Rect Cubic Filter PowScale Real Topology
open scoped Classical
variable {P L : Type*} [Fintype P] [Fintype L] {a k v : ℕ} {ha : R0.Legal a}
    {I : P → L → Prop} {G : SimpleGraph (Fin v)}

def Bound (ha : R0.Legal a) (I : P → L → Prop) (k : ℕ) : Prop :=
  ∀ᶠ v : ℕ in atTop, ∀ G : SimpleGraph (Fin v),
    (Glue.final (Glue.triple (Glue.small ha)) I).Free G → G.IsBipartite →
    (∀ x, G.degree x ≤ Cap.cap v (degreePower k)) →
    (heavy G 2 : ℝ) < (Real.sqrt v)^(4-delta k)

structure Instance (ha : R0.Legal a) (I : P → L → Prop) (k v : ℕ) (G : SimpleGraph (Fin v)) : Prop where
  length : a+1=2*k
  positive : 10^40<k
  edge : Nonempty (Glue.Edge I)
  free : (Glue.final (Glue.triple (Glue.small ha)) I).Free G
  bip : G.IsBipartite
  degree : ∀ x, G.degree x ≤ Cap.cap v (degreePower k)
  large : (k:ℝ) ≤ Real.sqrt v
  walk : ((2*k:ℕ):ℝ) ≤ (Real.sqrt v)^(eta k)
  block : ((4*Glue.avoidSize (Glue.small ha) I+2:ℕ):ℝ) ≤ (Real.sqrt v)^(eta k)
  colour : ((8:ℝ)^(4*Glue.avoidSize (Glue.small ha) I+7))^2 ≤ (Real.sqrt v)^(eta k)
  cost : (Cubic.bound a (Glue.avoidSize (Glue.small ha) I):ℝ) ≤ (Real.sqrt v)^(eta k)
  cap : (Cap.cap v (degreePower k):ℝ) ≤ (Real.sqrt v)^(1+eta k)
  heavy : (Real.sqrt v)^(4-delta k) ≤ (Turaudit.heavy G 2:ℝ)

theorem realize (hk : 10^40<k) (hl : a+1=2*k) (e : Glue.Edge I) (hb : ¬ Bound ha I k) :
    ∃ (v : ℕ) (G : SimpleGraph (Fin v)), Instance ha I k v G := by
  let B := Glue.avoidSize (Glue.small ha) I
  have hx := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := (tendsto_rpow_atTop (LossPower.eta_delta hk).1).comp hx
  by_contra! hh
  apply hb
  filter_upwards [hx.eventually (eventually_ge_atTop (k:ℝ)),
    ht.eventually (eventually_ge_atTop ((2*k:ℕ):ℝ)),
    ht.eventually (eventually_ge_atTop ((4*B+2:ℕ):ℝ)),
    ht.eventually (eventually_ge_atTop (((8:ℝ)^(4*B+7))^2)),
    ht.eventually (eventually_ge_atTop (Cubic.bound a B:ℝ)),
    LossPower.eventually_room hk 1 1] with v hv hw hB hc hC hr
  intro G hf hbi hd
  by_contra! he
  have hd' := (LossPower.cap_range hr.toScale (Real.sq_sqrt (Nat.cast_nonneg v)).symm).2
  exact hh v G ⟨hl,hk,⟨e⟩,hf,hbi,hd,hv,hw,hB,hc,hC,hd',he⟩

end Turaudit.Mass
