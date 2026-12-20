module

public import Audit.Rate
public import Mathlib.Topology.Sequences

/-! Subsequences use exactly the same host scales and restrictions. Logarithms are interpreted only on an eventual positive tail. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PowScale
open Filter Real Topology
open scoped Classical
variable {b : Base} {u v w : ℕ → ℕ} {a c d : ℝ} {j : ℕ}
variable {φ ψ : ℕ → ℕ}

def Base.sub (b : Base) (h : StrictMono φ) : Base := ⟨b.N ∘ φ,b.large.comp h.tendsto_atTop⟩

theorem AtMost.subseq {f : ℕ → ℝ} (h : AtMost b f a) (hp : StrictMono φ) :
    AtMost (b.sub hp) (f ∘ φ) a :=
  ⟨hp.tendsto_atTop.eventually h.nonneg,fun _ he => hp.tendsto_atTop.eventually (h.bound _ he)⟩

theorem AtLeast.subseq {f : ℕ → ℝ} (h : AtLeast b f a) (hp : StrictMono φ) :
    AtLeast (b.sub hp) (f ∘ φ) a :=
  fun _ he => hp.tendsto_atTop.eventually (h _ he)

theorem UpperRate.subseq (h : UpperRate b u a) (hp : StrictMono φ) :
    UpperRate (b.sub hp) (u ∘ φ) a := ⟨h.est.subseq hp⟩

theorem LowerRate.subseq (h : LowerRate b u a) (hp : StrictMono φ) :
    LowerRate (b.sub hp) (u ∘ φ) a := ⟨h.est.subseq hp⟩

theorem Rate.subseq (h : Rate b u a) (hp : StrictMono φ) :
    Rate (b.sub hp) (u ∘ φ) a := ⟨h.hi.subseq hp,h.lo.subseq hp⟩

theorem Rate.of_log (hp : ∀ᶠ i in atTop, 0<u i)
    (ht : Tendsto (fun i => logb (b.N i) (u i)) atTop (𝓝 a)) :
    Rate b u a := by
  refine ⟨⟨nat_bound fun ε he => ?_⟩,⟨fun ε he => ?_⟩⟩
  · filter_upwards [hp,b.large.eventually (eventually_gt_atTop 1),
      (tendsto_order.mp ht).2 (a+ε) (by linarith)] with i hi h₁ ht'
    exact (logb_le_iff_le_rpow h₁ (Nat.cast_pos.mpr hi)).mp ht'.le
  · filter_upwards [hp,b.large.eventually (eventually_gt_atTop 1),
      (tendsto_order.mp ht).1 (a-ε) (by linarith)] with i hi h₁ ht'
    exact (le_logb_iff_rpow_le h₁ (Nat.cast_pos.mpr hi)).mp ht'.le

theorem UpperRate.extract (h : UpperRate b u a) (hp : ∀ᶠ i in atTop, 0<u i) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (c : ℝ), Rate (b.sub hφ) (u ∘ φ) c := by
  let f := fun i => logb (b.N i) (u i)
  have hx : ∀ᶠ i in atTop, f i ∈ Set.Icc 0 (a+1) := by
    filter_upwards [hp,b.large.eventually (eventually_gt_atTop 1),
      h.est.bound 1 one_pos] with i hi h₁ he
    exact ⟨logb_nonneg h₁ (by exact_mod_cast hi),
      (logb_le_iff_le_rpow h₁ (Nat.cast_pos.mpr hi)).mpr he⟩
  obtain ⟨c,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq' hx.frequently
  exact ⟨φ,hφ,c,Rate.of_log (hφ.tendsto_atTop.eventually hp) ht⟩

theorem extract₂ (h : UpperRate b u a) (k : UpperRate b v c)
    (hp : ∀ᶠ i in atTop, 0<u i) (hq : ∀ᶠ i in atTop, 0<v i) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (r s : ℝ), Rate (b.sub hφ) (u ∘ φ) r ∧
      Rate (b.sub hφ) (v ∘ φ) s := by
  obtain ⟨φ,hφ,r,hr⟩ := h.extract hp
  obtain ⟨ψ,hψ,s,hs⟩ := (k.subseq hφ).extract (hφ.tendsto_atTop.eventually hq)
  exact ⟨_,hφ.comp hψ,r,s,hr.subseq hψ,hs⟩

end Turaudit.PowScale
