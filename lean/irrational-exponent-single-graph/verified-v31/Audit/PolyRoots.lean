module

public import Audit.PolyFactor
public import Audit.PolyLists

/-! A nonzero polynomial split over the auxiliary extension yields its actual bounded list of names in every assignment meeting the test. No splitting of the named minimal polynomial into distinct factors is required. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PolyName
open Finset Polynomial Local
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b d : ℕ}
    {R : Type} [Field R] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, R → K ω} {σ : ∀ ω, K ω ≃+* K ω}
variable (g : Fields Γ θ) {p q : R[X]}

def rootCost : ℕ → ℕ
  | 0 => 3
  | i+1 => rootCost i+4+mulCost (i+1)

theorem rootCost_ge (i : ℕ) : 3≤rootCost i := by
  cases i <;> rw [rootCost]
  omega

include g

theorem roots (hs : p.Splits) (hn : p≠0) (hd : p.natDegree≤d) :
    Witness Γ (rootCost d) (fun ω => ∀ x, (via (θ ω) p).eval x=0 →
      ∃ z, p.eval z=0 ∧ θ ω z=x) := by
  induction d generalizing p with
  | zero =>
    apply (const_root g (Nat.eq_zero_of_le_zero hd) hn).map
    exact fun _ h x hx => (h x hx).elim
  | succ d ih =>
    by_cases hz : p.natDegree=0
    · apply (const_root g hz hn).weaken (rootCost_ge (d+1)) |>.map
      exact fun _ h x hx => (h x hx).elim
    obtain ⟨a,q,rfl,hq,hl,hn'⟩ := factor (Nat.pos_of_ne_zero hz) hs
    have h := ih hq hn' (by omega)
    have hm := mul g ((natDegree_X_sub_C_le a).trans (Nat.succ_pos d)) (hl.le.trans hd)
    apply ((h.both (linear g a)).both hm).map
    rintro ω ⟨⟨h₁,h₂⟩,h₃⟩ x hx
    rw [h₃,h₂,eval_mul,eval_sub,eval_X,eval_C] at hx
    rcases mul_eq_zero.mp hx with he|he
    · exact ⟨a,by simp,(sub_eq_zero.mp he).symm⟩
    obtain ⟨z,hz,he⟩ := h₁ _ he
    exact ⟨z,by simp [hz],he⟩

end Turaudit.PolyName
