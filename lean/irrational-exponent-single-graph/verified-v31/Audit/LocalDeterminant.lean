module

public import Audit.LocalSums
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Exact finite field tests for a determinant. The budget permits the full permutation expansion and only its independence of the host order matters. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Local
open Finset Symbols
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b : ℕ}
    {L : Type} [Field L] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, L → K ω} {σ : ∀ ω, K ω ≃+* K ω}
open Matrix

def detCost (n : ℕ) := 1+Fintype.card (Equiv.Perm (Fin n))+
    Fintype.card (Equiv.Perm (Fin n))*(2+(1+n))

variable (g : Fields Γ θ)
include g

theorem Fields.neg (x : L) : Witness Γ 2 (fun ω => θ ω (-x) = -θ ω x) := by
  apply (g.zero.both (g.sub 0 x)).map
  intro ω h
  simpa [h.1] using h.2

theorem Fields.sign (s : ℤˣ) (x : L) :
    Witness Γ 2 (fun ω => θ ω (s • x)=s • θ ω x) := by
  rcases Int.units_eq_one_or s with rfl|rfl
  · exact Witness.free fun _ => by simp
  simpa [Units.smul_def] using g.neg x

theorem Fields.det {n : ℕ} (A : Matrix (Fin n) (Fin n) L) :
    Witness Γ (detCost n) (fun ω => θ ω A.det=(A.map (θ ω)).det) := by
  let p := fun s : Equiv.Perm (Fin n) => ∏ i, A (s i) i
  have hs := g.sum univ (fun s : Equiv.Perm (Fin n) => s.sign • p s)
  have ht := Witness.each (fun s : Equiv.Perm (Fin n) =>
    (g.sign s.sign (p s)).both (g.prod univ (fun i => A (s i) i)))
  rw [card_univ] at hs
  rw [card_univ,Fintype.card_fin] at ht
  apply (hs.both ht).map
  intro ω h
  rw [det_apply,det_apply]
  apply h.1.trans
  refine sum_congr rfl (fun i _ => ?_)
  exact (h.2 i).1.trans (congrArg (fun x => i.sign • x) (h.2 i).2)

end Turaudit.Local
