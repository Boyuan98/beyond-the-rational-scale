module

public import Exact.Uncap
public import Exact.Lower

/-! Matching ordinary upper and lower bounds for the very same fixed obstruction, at every sufficiently large order. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset PlaneModel Filter Real Topology Asymptotics
open scoped Classical

set_option exponentiation.threshold 50000
variable {k b B : ℕ} {Y : Condition k}

theorem upper (hk : Admissible k) (law : Mass.Law.{0,0} k) (hs : Strong Y b B) :
    ∀ z>coeff (alpha k), ∀ᶠ n : ℕ in atTop,
      ex (fixed hk Y b) n / (n:ℝ)^alpha k < z := by
  have h₀ := hk.1
  have hα := (alpha_bounds (show 119≤k by omega)).1
  have hand := (scale_exponents h₀).2.2.2.1
  have hF : Shape (fixed hk Y b) := Suitable.shape hk _ _
  have hu : LocalUpper (fixed hk Y b) (alpha k) (degreePower k) (coeff (alpha k)) :=
    fun _ hz => (cap_upper hk law hs hz).mono (fun _ h G hf hd => h G ⟨hf,hd⟩)
  intro z hz
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  filter_upwards [eventually_gt_atTop 0,
    lift_upper hF hα hand (coeff_pos hα) (coeff_small hα) hu hr] with n hn hh
  exact lt_of_le_of_lt ((div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^alpha k)).mpr hh) hr'

theorem limit_of_strong (hk : Admissible k) (law : Mass.Law.{0,0} k)
    (hs : Strong Y b B) {p₀ : ℕ} (ha : Abundant Y p₀) :
    Tendsto (fun n : ℕ => (extremalNumber n (fixed hk Y b):ℝ) / (n:ℝ)^alpha k)
      atTop (𝓝 (coeff (alpha k))) :=
  tendsto_order.mpr ⟨lower ha hk b,upper hk law hs⟩

theorem at_parameter (hk : Admissible k) (law : Mass.Law.{0,0} k) :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)), Shape F ∧
      Tendsto (fun n : ℕ => (extremalNumber n F:ℝ)/(n:ℝ)^alpha k)
        atTop (𝓝 (coeff (alpha k))) := by
  obtain ⟨f,C,b,B,h⟩ := Pull.choose hk
  let : NeZero k := ⟨hk.2.1.ne_zero⟩
  exact ⟨_,fixed hk (Level.same f C) b,Suitable.shape hk _ _,
    limit_of_strong hk law h (Level.abundant f C)⟩

theorem all_large :
    ∃ K : ℕ, ∀ k : ℕ, K < k → k.Prime → k ≡ 1 [MOD 117] →
      let a := 2 - (k:ℝ)/(2*(k:ℝ)-117-Real.sqrt 2/(10^4*(k:ℝ)))
      Irrational a ∧ 4/3 < a ∧ a < 3/2 ∧ 0 < (a-1)^(a-1)/a^a ∧
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)), F.Connected ∧ F.IsBipartite ∧
        (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧
        Tendsto (fun n : ℕ => (extremalNumber n F:ℝ)/(n:ℝ)^a)
          atTop (𝓝 ((a-1)^(a-1)/a^a)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp Mass.eventually_law.{0,0}
  refine ⟨max N (10^40),?_⟩
  intro k hk hp hr a
  have hA : Admissible k := ⟨(max_lt_iff.mp hk).2,hp,hr⟩
  obtain ⟨m,F,hF,hl⟩ := at_parameter hA (hN k (max_lt_iff.mp hk).1.le)
  have ha : a=alpha k := by norm_num [a,alpha,exponent,den,xi,Turaudit.C]
  rw [ha]
  have hb := alpha_bounds (show 119≤k by have := hA.1;omega)
  exact ⟨alpha_irrational hp.pos,alpha_large (by have := hA.1;omega),hb.2,coeff_pos hb.1,
    m,F,hF.1,hF.2.1,hF.2.2.1,hF.2.2.2,hl⟩

theorem one :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)) (a : ℝ), F.Connected ∧ F.IsBipartite ∧
      (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧ Irrational a ∧ 4/3 < a ∧ a < 3/2 ∧
      0 < (a-1)^(a-1)/a^a ∧
      Tendsto (fun n : ℕ => (extremalNumber n F:ℝ)/(n:ℝ)^a)
        atTop (𝓝 ((a-1)^(a-1)/a^a)) := by
  obtain ⟨K,hK⟩ := all_large
  obtain ⟨k,hp,hk,hr⟩ := choose_k K
  obtain ⟨hi,hl,hu,hc,m,F,h₁,h₂,h₃,h₄,h₅⟩ := hK k hk hp hr
  exact ⟨m,F,_,h₁,h₂,h₃,h₄,hi,hl,hu,hc,h₅⟩

end Turaudit.Exact
