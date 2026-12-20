module

public import Audit.PerturbConjugate

/-! Bounded local arithmetic names both a polynomial value and each candidate coefficient. Equalities can be requested separately at any input. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Perturb
open Finset Matrix Fibre Slice OrbitRows
open scoped Classical
open Local
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {k b m D : ℕ} {R : Type} [Field R]
    {K : Ω → Type} [∀ ω, Field (K ω)] {θ : ∀ ω, R → K ω}

def price (m : ℕ) := 1+m+m*(2+m)

theorem eval_paid (g : Fields Γ θ) (c : Fin m → R) (x : R) :
    Witness Γ (price m) (fun ω => θ ω (Fibre.eval c x)=Fibre.eval (θ ω ∘ c) (θ ω x)) := by
  have hs := g.sum univ (fun j : Fin m => x^j.val*c j)
  have hm := Witness.each fun j : Fin m =>
    (((g.pow x j.val).both (g.mul (x^j.val) (c j))).weaken (v:=2+m) (by omega))
  rw [card_univ,Fintype.card_fin] at hs
  rw [Fintype.card_fin] at hm
  apply (hs.both hm).map
  intro ω h
  apply Eq.trans h.1
  refine sum_congr rfl fun j _ => ?_
  rw [(h.2 j).2,(h.2 j).1]
  rfl

def itemCost (k D : ℕ) := 1+price k+k*(1+2*D)

theorem named_item (g : Fields Γ θ) (p : Rows b m R) (ζ : R) (u : Attempt k b m D)
    (i : Fin b) (l : Fin m) :
    Witness Γ (itemCost k D) (fun ω =>
      θ ω (tweak p ζ u i l)=tweak (named (θ ω) p) (θ ω ζ) u i l) := by
  let c := fun j => ((u (i,j,l)).val:R)
  have ha := Witness.each fun j : Fin k =>
    (g.nat (u (i,j,l)).val).weaken (v:=1+2*D) (by have := (u (i,j,l)).isLt;omega)
  rw [Fintype.card_fin] at ha
  apply (((g.add (p i l) (Fibre.eval c ζ)).both (eval_paid g c ζ)).both ha).map
  intro ω h
  have he : θ ω ∘ c = fun j => ((u (i,j,l)).val:K ω) := funext h.2
  exact h.1.1.trans (by rw [h.1.2,he];rfl)

theorem named_tweak (g : Fields Γ θ) (p : Rows b m R) (ζ : R) (u : Attempt k b m D) :
    Witness Γ (b*(m*itemCost k D)) (fun ω =>
      named (θ ω) (tweak p ζ u)=tweak (named (θ ω) p) (θ ω ζ) u) := by
  have hh := Witness.each fun i => Witness.each fun l => named_item g p ζ u i l
  rw [Fintype.card_fin,Fintype.card_fin] at hh
  exact hh.map fun _ h => funext fun i => funext (h i)

end Turaudit.Perturb
