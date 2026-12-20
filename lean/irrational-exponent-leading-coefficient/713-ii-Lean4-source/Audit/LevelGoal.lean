module

public import Audit.LevelAbundance
public import Audit.ProjectCounting

/-! Unconditional all-order lower bounds with every fixed loss for one graph attached to the variable-level class. Only rigidity is needed for the corresponding weak upper bound. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Level
open Finset PlaneModel QE
open scoped Classical
open Filter
variable {k b c : ℕ} [NeZero k]

theorem lower (hk : Admissible k) (f : System k) (c b : ℕ) :
    Shape (PlaneModel.fixed hk (same f c) b) ∧
    (∀ δ : ℝ, 0<δ → Lower (ex (PlaneModel.fixed hk (same f c) b)) (alpha k-δ)) ∧
    (UniformWindow k ∨ Aux.OrdinaryPNT →
      Lower (ex (PlaneModel.fixed hk (same f c) b)) (alpha k)) :=
  ⟨Suitable.shape hk _ b,(abundant f c).losses hk b,
    Or.rec ((abundant f c).sharp hk b) ((abundant f c).ordinary hk b)⟩

theorem result (hk : Admissible k) (hl : Mass.Law.{0,0} k)
    {f : System k} (h : Project.Rigidity (same f c) b) :
    Core.Outcome (PlaneModel.fixed hk (same f c) b) k ∧
    (UniformWindow k ∨ Aux.OrdinaryPNT →
      Lower (ex (PlaneModel.fixed hk (same f c) b)) (alpha k)) :=
  (h.ready hk (abundant f c)).result hl hk

def Goal (k : ℕ) :=
  ∃ f : System k, ∃ c b, Project.Rigidity (same f c) b

theorem weak (h : ∀ᶠ k : ℕ in atTop, Admissible k → Goal k) : OneWeak := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨k,hk,ha,hl⟩ := Mass.choose.{0,0} N
  obtain ⟨f,c,b,hb⟩ := hN k hk.le ha
  let : NeZero k := ⟨ha.2.1.ne_zero⟩
  have hv := (result ha hl hb).1
  exact ⟨k,ha,_,PlaneModel.fixed ha (same f c) b,hv.shape,hv.weak⟩

theorem paper (h : ∀ᶠ k : ℕ in atTop, Admissible k → Goal k)
    (hθ : (∀ᶠ k : ℕ in atTop, Admissible k → UniformWindow k) ∨ Aux.OrdinaryPNT) :
    PaperGoal := by
  apply PlaneModel.conditional _ hθ
  filter_upwards [h] with k hs hk
  obtain ⟨f,c,b,hb⟩ := hs hk
  let : NeZero k := ⟨hk.2.1.ne_zero⟩
  exact ⟨same f c,b,c,hb.ready hk (abundant f c)⟩

end Turaudit.Level
