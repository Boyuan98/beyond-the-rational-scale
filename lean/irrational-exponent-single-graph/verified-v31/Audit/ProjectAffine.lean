module

public import Audit.ProjectMatch

/-! Nonverticality is reflected with one zero test. Normalising over the recovered plane and then transporting the projective equality yields the actual slope and intercept. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Project
open Finset Module PlaneModel Vectors Matrix Local
open scoped Classical
variable {k : ℕ} {R : Type} [Field R] {Ω : Type*} {Γ : Set (Ω → Prop)}
    {T : Ω → Tower k} {ψ : ∀ ω, R → (T ω).K}
    {x : Vec R}

def pair (x : Vec R) : R × R := (x 0/(-x 1),x 2/(-x 1))

theorem as_row (hx : x 1≠0) : Rel x (row (pair x)) := by
  refine ⟨-x 1,neg_ne_zero.mpr hx,?_⟩
  funext i
  fin_cases i
  · exact (mul_div_cancel₀ (x 0) (neg_ne_zero.mpr hx)).symm
  · change x 1=(-x 1)*(-1)
    simp
  exact (mul_div_cancel₀ (x 2) (neg_ne_zero.mpr hx)).symm

theorem nonvertical {b : ℕ} (g : Fields Γ (K:=fun ω => (T ω).K) ψ)
    (hc : Cons Γ b) (hb : 24≤b)
    (h : Witness Γ 23 (fun ω => AffineAt (T ω) (ψ ω) x)) : x 1≠0 := by
  intro hz
  obtain ⟨ω,⟨l,_,s,hs,he⟩,h0⟩ := (h.both g.zero).realize hc hb
  have h₁ : ψ ω (x 1)=s*(-1) := congrFun he 1
  exact (mul_ne_zero hs (neg_ne_zero.mpr one_ne_zero)) (h₁.symm.trans (hz ▸ h0))

theorem choose_pair (g : Fields Γ (K:=fun ω => (T ω).K) ψ)
    (hx : x 1≠0)
    (h : Witness Γ 23 (fun ω => AffineAt (T ω) (ψ ω) x)) :
    Witness Γ 31 (fun ω => (ψ ω (pair x).1,ψ ω (pair x).2)∈(T ω).lines) := by
  have hn := g.zero.both (g.one.both (g.sub 0 1))
  apply (h.both ((g.rel (as_row hx)).both hn)).map
  rintro ω ⟨⟨l,hl,he⟩,hr,hz,ho,hs⟩
  have h₁ : ψ ω (-1) = -1 := by simpa [hz,ho] using hs
  have hv : via (ψ ω) (row (pair x))=row (ψ ω (pair x).1,ψ ω (pair x).2) := by
    funext i
    fin_cases i <;> first | rfl | exact h₁
  rw [hv] at hr
  rwa [row_eq (hr.symm.trans he)]

end Turaudit.Project
