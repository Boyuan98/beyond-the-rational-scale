module

public import Audit.ProjectAffine

/-! One common frame and the individual automorphism relations imply the full line bound in §6.5. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Project
open Finset Module PlaneModel Vectors Matrix Local
open scoped Classical
variable {k : ℕ} {R : Type} [Field R] {Ω : Type*} {Γ : Set (Ω → Prop)}
    {T : Ω → Tower k} {ψ : ∀ ω, R → (T ω).K}
    {U : ∀ ω, Vec (T ω).K ≃ₗ[(T ω).K] Vec (T ω).K}
    {V : Vec R ≃ₗ[R] Vec R}
variable {J : Type} [Fintype J] [Fintype R] {τ : R ≃+* R}
    {j : J → Vec R}

def limit (k : ℕ) := Outer.budget k*31+24

theorem bound (g : Outer.Phase Γ T ψ τ) (hc : Cons Γ (limit k))
    (hk : k.Prime) (hw : 118≤k) (i₀ : J) (hj : Faithful j)
    (h : Witness Γ 1 (fun ω => Match (ψ ω) V (U ω)))
    (hl : ∀ i, Witness Γ 1 (fun ω => Carries (T ω) (ψ ω) (U ω) (j i))) :
    (Fintype.card J:ℝ) ≤ (Fintype.card R:ℝ)^(den k (xi k)/k) := by
  let x := adjoint V ∘ j
  have hx : ∀ i, x i 1≠0 :=
    fun i => nonvertical g.fields hc (by unfold limit;omega) (carry g.fields h (hl i))
  have hi : Function.Injective (pair ∘ x) := by
    intro i l he
    apply (faithful hj V).2
    have hr := as_row (hx i)
    rw [show pair (x i)=pair (x l) from he] at hr
    exact hr.trans (as_row (hx l)).symm
  let P : Outer.Family R J := ⟨i₀,pair ∘ x,hi⟩
  have hs : Outer.Phase (stage Γ 31) T ψ τ :=
    ⟨fun f => (g.fields f).unit (by decide),
      fun y => Witness.unit (show Witness Γ 1 _ from g.track y) (by decide)⟩
  refine hs.bound (hc.stage (by unfold limit;omega)) hk hw P ?_
  exact fun i => (choose_pair g.fields (hx i) (carry g.fields h (hl i))).unit (le_refl _)

end Turaudit.Project
