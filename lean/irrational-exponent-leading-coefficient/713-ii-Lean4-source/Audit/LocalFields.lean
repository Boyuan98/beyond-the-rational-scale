module

public import Audit.LocalWitness

/-! Five field facts, taken individually, are enough to verify every short computation. The evaluating fields may change with the assignment. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Local
open Finset Symbols
open scoped Classical
variable {Ω I : Type*} {Γ : Set (Ω → Prop)} {u v b : ℕ}
    {P Q : Ω → Prop}
variable {L : Type} [Field L] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, L → K ω}

def Fields (Γ : Set (Ω → Prop)) (θ : ∀ ω, L → K ω) : Prop :=
  ∀ f : Symbols.Fact L, Witness Γ 1 (fun ω => f.holds (θ ω))

variable (g : Fields Γ θ) {x y : L}

theorem Fields.ne (g : Fields Γ θ) (hn : x≠y) : Witness Γ 1 (fun ω => θ ω x≠θ ω y) :=
  g (.ne x y hn)

include g

theorem Fields.zero : Witness Γ 1 (fun ω => θ ω 0=0) := g .zero

theorem Fields.one : Witness Γ 1 (fun ω => θ ω 1=1) := g .one

theorem Fields.add (x y : L) : Witness Γ 1 (fun ω => θ ω (x+y)=θ ω x+θ ω y) :=
  g (.add x y)

theorem Fields.mul (x y : L) : Witness Γ 1 (fun ω => θ ω (x*y)=θ ω x*θ ω y) :=
  g (.mul x y)

theorem Fields.sub (x y : L) : Witness Γ 1 (fun ω => θ ω (x-y)=θ ω x-θ ω y) := by
  apply (g.add (x-y) y).map
  intro ω h
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem Fields.nz (hx : x≠0) : Witness Γ 2 (fun ω => θ ω x≠0) :=
  ((g.ne hx).both g.zero).map (fun _ h e => h.1 (e.trans h.2.symm))

theorem Fields.reflect (hc : Cons Γ b) (h : Witness Γ u (fun ω => θ ω x=θ ω y))
    (hu : u+1≤b) : x=y := by
  by_contra hn
  obtain ⟨ω,he,ht⟩ := (h.both (g.ne hn)).realize hc hu
  exact ht he

theorem Fields.inv (x : L) : Witness Γ 4 (fun ω => θ ω x⁻¹=(θ ω x)⁻¹) := by
  by_cases hx : x=0
  · subst x
    exact (g.zero.weaken (v:=4) (by decide)).map fun _ hh => by rw [inv_zero,hh,inv_zero]
  apply (((g.nz hx).both g.one).both (g.mul x x⁻¹)).map
  intro ω h
  have hh := h.2
  rw [mul_inv_cancel₀ hx,h.1.2] at hh
  exact mul_left_cancel₀ h.1.1 (hh.symm.trans (mul_inv_cancel₀ h.1.1).symm)

theorem Fields.div (x y : L) : Witness Γ 5 (fun ω => θ ω (x/y)=θ ω x/θ ω y) := by
  apply ((g.inv y).both (g.mul x y⁻¹)).map
  intro ω h
  rw [div_eq_mul_inv,h.2,h.1,div_eq_mul_inv]

theorem Fields.square (x : L) : Witness Γ 1 (fun ω => θ ω (x^2)=(θ ω x)^2) :=
  (g.mul x x).map (fun _ hh => by rw [sq,sq,hh])

theorem Fields.nat (n : ℕ) : Witness Γ (1+2*n) (fun ω => θ ω n=n) := by
  induction n with
  | zero => simpa using g.zero
  | succ n ih =>
    apply (ih.both (g.one.both (g.add n 1))).weaken (v:=1+2*(n+1)) (by omega) |>.map
    intro ω h
    rw [Nat.cast_succ,h.2.2,h.1,h.2.1,Nat.cast_succ]

theorem Fields.pow (x : L) (n : ℕ) : Witness Γ (1+n) (fun ω => θ ω (x^n)=(θ ω x)^n) := by
  induction n with
  | zero => simpa using g.one
  | succ n ih =>
    apply (ih.both (g.mul (x^n) x)).map
    intro ω h
    rw [pow_succ,h.2,h.1,pow_succ]

end Turaudit.Local
