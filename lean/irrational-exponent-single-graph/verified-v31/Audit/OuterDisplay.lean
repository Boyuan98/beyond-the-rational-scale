module

public import Audit.OuterVector

/-! Pass from affine lines and outer automorphism tests directly to a roster. The unrestricted coordinates are named simultaneously, and the smaller field facts are taken in the same universe of assignments. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Outer
open Finset Module PlaneField PlaneModel Local
open scoped Classical
variable {k : ℕ} {R : Type} [Field R] {τ : R ≃+* R} 
    {Ω : Type*} {Γ : Set (Ω → Prop)} {T : Ω → Tower k} {ψ : ∀ ω, R → (T ω).K}
variable {J : Type} [Fintype R]

structure Family (R J : Type) where
  base : J
  pair : J → R × R
  inj : Function.Injective pair

def Family.roster (P : Family R J) (τ : R ≃+* R) (hk : 118≤k) :
    Inner.Roster k R ↥(fix τ) J where
  base := P.base
  pair := P.pair
  inj := P.inj
  slots i := unpack hk (vector ↥(fix τ) k (P.pair i).1 (P.pair i).2)

def Family.Valid (P : Family R J) (Γ : Set (Ω → Prop)) (T : Ω → Tower k)
    (ψ : ∀ ω, R → (T ω).K) :=
  ∀ i, Witness Γ 1 (fun ω => (ψ ω (P.pair i).1,ψ ω (P.pair i).2)∈(T ω).lines)

def cost (k : ℕ) := 4+k*per k

theorem Phase.display (g : Phase Γ T ψ τ) (P : Family R J)
    (hP : P.Valid Γ T ψ) (hk : 118≤k) (hd : finrank (fix τ) R=k) :
    Inner.Display (P.roster τ hk) (stage Γ (cost k)) T ψ (name T ψ τ) := by
  refine ⟨fun f => (g.fields f).unit (by unfold cost;omega),
    fun f => (g.fact f).unit (by unfold cost;omega),?_⟩
  intro i
  apply ((hP i).both (g.all hd (P.pair i).1 (P.pair i).2)).unit
    (v:=cost k) (by unfold cost;omega) |>.map
  intro ω hw
  refine ⟨hw.1,?_⟩
  change unpack hk (vector (T ω).a.L k (ψ ω (P.pair i).1) (ψ ω (P.pair i).2))=_
  rw [←hw.2,unpack_via]
  rfl

end Turaudit.Outer
