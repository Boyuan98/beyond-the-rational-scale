module

public import Audit.MassInstance
public import Audit.MassTotal

/-! Only k tends to infinity in the two exponents. The host order may be chosen independently at every index after the graph parameters. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Mass
open Finset SimpleGraph Rect Cubic Filter PowScale Real Topology
open scoped Classical
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {a k v : ℕ → ℕ}
    {ha : ∀ i, R0.Legal (a i)} {F : ∀ i, E i → Y i → Prop}
    {G : ∀ i, SimpleGraph (Fin (v i))} {b : Base}

theorem parameters (hk : Tendsto k atTop atTop) :
    Tendsto (eta ∘ k) atTop (𝓝 0) ∧ Tendsto (delta ∘ k) atTop (𝓝 0) := by
  have hh := Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hk)
  have hx := Real.tendsto_sqrt_atTop.comp hh
  constructor
  · simpa only [Function.comp_def,eta,one_div] using tendsto_inv_atTop_zero.comp hh
  · simpa only [Function.comp_def,delta,one_div] using tendsto_inv_atTop_zero.comp hx

theorem growing (hk : Tendsto k atTop atTop)
    (hi : ∀ i, Instance (ha i) (F i) (k i) (v i) (G i)) :
    Tendsto (fun i => Real.sqrt (v i)) atTop atTop :=
  tendsto_atTop_mono (fun i => (hi i).large) ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hk)

theorem max_eta {f : ℕ → ℝ} (h : Tendsto (eta ∘ k) atTop (𝓝 0))
    (hn : ∀ i, 0≤f i) (hf : ∀ i, f i ≤ b.N i ^ (eta (k i))) :
    AtMost b f 0 := by
  refine ⟨Eventually.of_forall hn,fun ε he => ?_⟩
  filter_upwards [b.one,h.eventually (gt_mem_nhds he)] with i hi hh
  exact (hf i).trans (Real.rpow_le_rpow_of_exponent_le hi (by rw [zero_add];exact hh.le))

theorem lower_delta (h : Tendsto (delta ∘ k) atTop (𝓝 0))
    (hf : ∀ i, b.N i ^ (4-delta (k i)) ≤ (heavy (G i) 2:ℝ)) :
    LowerRate b (fun i => heavy (G i) 2) 4 := by
  refine ⟨fun ε he => ?_⟩
  filter_upwards [b.one,h.eventually (gt_mem_nhds he)] with i hi hh
  exact (Real.rpow_le_rpow_of_exponent_le hi (sub_le_sub_left hh.le 4)).trans (hf i)

theorem upper_cap (h : Tendsto (eta ∘ k) atTop (𝓝 0))
    (hf : ∀ i, (Cap.cap (v i) (degreePower (k i)):ℝ) ≤ b.N i ^ (1+eta (k i))) :
    UpperRate b (fun i => Cap.cap (v i) (degreePower (k i))) 1 := by
  refine ⟨nat_bound fun ε he => ?_⟩
  filter_upwards [b.one,h.eventually (gt_mem_nhds he)] with i hi hh
  exact (hf i).trans (Real.rpow_le_rpow_of_exponent_le hi (add_le_add_right hh.le 1))

theorem upper_size (hs : ∀ i, (v i:ℝ)=(b.N i)^2) :
    UpperRate b (fun i => Fintype.card (Fin (v i))) 2 := by
  constructor
  simpa only [Fintype.card_fin,hs,Real.rpow_two] using (power b 2)

end Turaudit.Mass
