module

public import Audit.ProjectRequests
public import Audit.PlaneOutcome

/-! Reduce the remaining counting assertion to a common projectivity and the outer automorphism. Its hypotheses refer only to actual finite field configurations, a marked line and local consistency. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Project
open Finset Module PlaneModel Vectors Matrix Local
open scoped Classical
open Filter
variable {k b : ℕ} {R I J : Type} [Field R] {Y : Condition k}
    {x : I → Vec R} {j : J → Vec R}
variable [Fintype R] [Fintype I] [Fintype J]

def Rich (k : ℕ) (x : I → Vec R) (j : J → Vec R) (l : J) :=
  (Fintype.card R:ℝ)^(1+beta k)≤Fintype.card I ∧
  (Fintype.card R:ℝ)^(1+beta k)≤Fintype.card J ∧
  (Fintype.card R:ℝ)^(beta k)+1≤(univ.filter fun i => j l ⬝ᵥ x i=0).card

def Rigidity (Y : Condition k) (b : ℕ) : Prop :=
  ∃ q₀ : ℕ, ∀ (R I J : Type) [Field R] [Fintype R] [Fintype I] [Fintype J]
    (x : I → Vec R) (j : J → Vec R) (l : J),
    q₀≤Fintype.card R → Faithful x → Faithful j →
    (∀ i, Vectors.Normal (x i)) → (∀ i, Vectors.Normal (j i)) →
    Rich k x j l → Cons (base Y x j) b → Unified Y x j (limit k)

omit [Fintype I] in
theorem Unified.bound (h : Unified Y x j (limit k)) (hk : Admissible k)
    (l : J) (hj : Faithful j) :
    (Fintype.card J:ℝ)≤(Fintype.card R:ℝ)^(den k (xi k)/k) := by
  obtain ⟨Γ,τ,V,hs,hc,hn,hv⟩ := h
  have hw : 118≤k := by have := hk.1;omega
  exact Project.bound (Ω:=Scene Y R) (Γ:=Γ) (T:=fun w => w.T) (ψ:=fun w => w.φ)
    (U:=fun w => w.U) (V:=V) (τ:=τ) (j:=j) (phase hs hn) hc hk.2.1 hw l hj hv (line_at hs)

theorem Rigidity.counting (h : Rigidity Y b) (hk : Admissible k) :
    Counting k (Suitable.records (classOf Y) b) := by
  obtain ⟨q₀,hq⟩ := h
  filter_upwards [eventually_ge_atTop q₀] with q hq'
  rintro p m t ⟨A,rfl,rfl,rfl,rfl⟩ hp hm ht
  have hu := hq _ _ _ A.x A.j A.l hq' A.px A.lj A.pn A.ln
    ⟨hp,hm,ht⟩ (consistent A.ok)
  exact hu.bound hk A.l A.lj

theorem Rigidity.ready {p₀ : ℕ} (h : Rigidity Y b) (hk : Admissible k)
    (ha : Abundant Y p₀) : Ready Y b p₀ :=
  ⟨ha,h.counting hk⟩

end Turaudit.Project
