module

public import Audit.PlaneLower

/-! Two outstanding geometric requirements on one condition. For the same single forbidden graph, two alternative analytic hypotheses can be used to obtain the constant-factor lower bound. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PlaneModel
open Finset Module Catalog Vectors Matrix SimpleGraph
open scoped Classical
open Suitable Filter
variable {k b p₀ : ℕ} {Y : Condition k}

structure Ready (Y : Condition k) (b p₀ : ℕ) : Prop where
  abundant : Abundant Y p₀
  count : Counting k (records (classOf Y) b)

theorem Ready.result (h : Ready Y b p₀) (hl : Mass.Law.{0,0} k) (hk : Admissible k) :
    Core.Outcome (fixed hk Y b) k ∧
    (UniformWindow k ∨ Aux.OrdinaryPNT → Lower (ex (fixed hk Y b)) (alpha k)) := by
  refine ⟨Catalog.result hl hk (threshold b) (by decide : 0<6) (by norm_num : (0:ℝ)<1/8)
    (h.abundant.supply hk) (Certificate.read (classOf Y) (le_refl _)) h.count,?_⟩
  exact Or.rec (h.abundant.sharp hk b) (h.abundant.ordinary hk b)

theorem choose (N : ℕ) :
    ∃ k, N<k ∧ ∃ hk : Admissible k, ∀ (Y : Condition k) (b p₀ : ℕ), Ready Y b p₀ →
      Core.Outcome (fixed hk Y b) k ∧
      (UniformWindow k ∨ Aux.OrdinaryPNT → Lower (ex (fixed hk Y b)) (alpha k)) := by
  obtain ⟨k,hk,ha,hl⟩ := Mass.choose.{0,0} N
  exact ⟨k,hk,ha,fun _ _ _ h => h.result hl ha⟩

theorem conditional (h : ∀ᶠ k : ℕ in atTop, Admissible k → ∃ Y : Condition k, ∃ b p₀, Ready Y b p₀)
    (hθ : (∀ᶠ k : ℕ in atTop, Admissible k → UniformWindow k) ∨ Aux.OrdinaryPNT) :
    PaperGoal := by
  have ha : ∀ᶠ k : ℕ in atTop, Admissible k → UniformWindow k ∨ Aux.OrdinaryPNT := by
    rcases hθ with h₁|h₂
    · exact h₁.mono fun _ hk a => Or.inl (hk a)
    exact Eventually.of_forall fun _ _ => Or.inr h₂
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h.and ha).and Mass.eventually_law.{0,0})
  refine ⟨max N (10^40),?_⟩
  intro k hk hp hr
  have h₀ : Admissible k := ⟨(max_lt_iff.mp hk).2,hp,hr⟩
  obtain ⟨⟨hy,hw⟩,hl⟩ := hN k (max_lt_iff.mp hk).1.le
  obtain ⟨Y,b,p₀,hY⟩ := hy h₀
  obtain ⟨ho,hs⟩ := hY.result hl h₀
  exact ⟨_,fixed h₀ Y b,ho.shape,hs (hw h₀),ho.upper⟩

end Turaudit.PlaneModel
