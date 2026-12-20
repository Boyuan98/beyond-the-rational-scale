module

public import Audit.LocalFields

/-! Reflect a fixed lower cutoff on the characteristic. The number of additions is fixed before the consistency level is set. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Local
open Finset Symbols
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b : ℕ}
    {L : Type} [Field L] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, L → K ω} {σ : ∀ ω, K ω ≃+* K ω}

theorem Fields.characteristic [Fintype L] (g : Fields Γ θ) (hc : Cons Γ b)
    (hb : 2+2*u≤b) (hg : ∀ ω, u<ringChar (K ω)) :
    u<ringChar L := by
  by_contra! hp
  obtain ⟨ω,h₁,h₂⟩ := (g.zero.both (g.nat (ringChar L))).realize hc (by omega)
  have ha : ((ringChar L):L)=0 := (ringChar.spec L _).mpr dvd_rfl
  rw [ha,h₁] at h₂
  have hd := (ringChar.spec (K ω) _).mp h₂.symm
  exact (hg ω).not_ge ((Nat.le_of_dvd (CharP.char_is_prime L (ringChar L)).pos hd).trans hp)

end Turaudit.Local
