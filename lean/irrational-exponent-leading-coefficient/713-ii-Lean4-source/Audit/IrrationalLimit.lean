module

public import Audit.ProjectiveRigidity
public import Audit.FKS
public import Audit.SWTransfer

/-! An unconditional limit for a single ordinary forbidden graph. The sharp lower bound in the final three implications still has an explicit analytic premise. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Result
open SimpleGraph Filter Topology
open scoped Classical
theorem all : ∀ᶠ k : ℕ in atTop, Admissible k →
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)),
      Core.Outcome F k ∧
      (∀ δ : ℝ, 0<δ → Lower (ex F) (alpha k-δ)) ∧
      (UniformWindow k ∨ Aux.OrdinaryPNT → Lower (ex F) (alpha k)) := by
  filter_upwards [Mass.eventually_law.{0,0}] with k hl hk
  obtain ⟨f,c,b,h⟩ := Projective.goal hk
  let : NeZero k := ⟨hk.2.1.ne_zero⟩
  obtain ⟨ho,he⟩ := Level.result hk hl h
  exact ⟨_,PlaneModel.fixed hk (Level.same f c) b,ho,(Level.lower hk f c b).2.1,he⟩

theorem weak_family : ∀ᶠ k : ℕ in atTop, Admissible k → WeakAt k := by
  filter_upwards [all] with k h hk
  obtain ⟨_,_,ho,_⟩ := h hk
  exact ho.at_k.1

theorem weak : OneWeak := Level.weak (Eventually.of_forall fun _ => Projective.goal)

theorem single :
    ∃ (k m : ℕ) (F : SimpleGraph (Fin m)), Admissible k ∧
      Shape F ∧ Irrational (alpha k) ∧ 1<alpha k ∧ alpha k<3/2 ∧
      Upper (ex F) (alpha k) ∧ (∀ δ : ℝ, 0<δ → Lower (ex F) (alpha k-δ)) ∧
      WeakRate (ex F) (alpha k) ∧
      Tendsto (rate (ex F)) atTop (𝓝 (alpha k)) ∧
      (∀ q : ℚ, ¬(Lower (ex F) q ∧ Upper (ex F) q)) ∧
      (UniformWindow k ∨ Aux.OrdinaryPNT → Lower (ex F) (alpha k)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp all
  obtain ⟨k,hk,ha,_⟩ := Mass.choose.{0,0} N
  obtain ⟨m,F,ho,hd,hs⟩ := hN k hk.le ha
  have hb := alpha_bounds (show 119≤k by have := ha.1;omega)
  exact ⟨k,m,F,ha,ho.shape,ho.irrational,hb.1,hb.2,ho.upper,hd,ho.weak,ho.log_limit,
    ho.exclude,hs⟩

theorem irrational_limit :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)) (a : ℝ), F.Connected ∧ F.IsBipartite ∧
      (cycleGraph 4).Free F ∧ ¬F.IsAcyclic ∧ Irrational a ∧ 1<a ∧ a<3/2 ∧
      Tendsto (fun n : ℕ => Real.log (extremalNumber n F : ℝ) / Real.log (n:ℝ))
        atTop (𝓝 a) := by
  obtain ⟨k,m,F,_,h,hi,hl,hu,_,_,_,ht,_⟩ := single
  exact ⟨m,F,alpha k,h.1,h.2.1,h.2.2.1,h.2.2.2,hi,hl,hu,ht⟩

theorem sharp_of_ordinary (h : Aux.OrdinaryPNT) : PaperGoal :=
  Level.paper (Eventually.of_forall fun _ => Projective.goal) (Or.inr h)

theorem sharp_of_fks (h : Aux.FKS28) : PaperGoal :=
  sharp_of_ordinary (Aux.ordinary_of_FKS h)

theorem sharp_of_sw (h : Analytic.SW3) : PaperGoal :=
  Level.paper (Eventually.of_forall fun _ => Projective.goal)
    (Or.inl (Eventually.of_forall fun k _ => Analytic.uniform h k))

end Turaudit.Result
