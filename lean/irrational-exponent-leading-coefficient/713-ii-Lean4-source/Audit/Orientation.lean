module

public import Audit.Incidence
public import Audit.Projective
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A connected subgraph of a bipartite host has only two possible
orientations. In a dual realization, the point representatives are
the old linear forms and the lines are evaluation functionals. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Inc
open SimpleGraph
variable {P L Q M : Type*} {I : P → L → Prop} {J : Q → M → Prop}

def side : P ⊕ L → Bool
  | .inl _ => false
  | .inr _ => true

theorem opposite {x y : P ⊕ L} (h : (graph I).Adj x y) : side x ≠ side y := by
  cases x <;> cases y
  · exact False.elim h
  · simp [side]
  · simp [side]
  · exact False.elim h

def Embeds (I : P → L → Prop) (J : Q → M → Prop) :=
  ∃ p : P → Q, ∃ l : L → M, Function.Injective p ∧ Function.Injective l ∧
    ∀ x i, I x i → J (p x) (l i)

theorem split (hc : (graph I).Connected) (g : (graph I).Copy (graph J)) :
    Embeds I J ∨ Embeds I (fun m q => J q m) := by
  obtain ⟨z⟩ := hc.nonempty
  have eq : ∀ x, (side (g x) = side x ↔ side (g z) = side z) := by
    intro x
    have h := (reachable_iff_reflTransGen _ _).mp (hc z x)
    induction h with
    | refl => exact Iff.rfl
    | @tail a b _ hab ih =>
      refine Iff.trans ?_ ih
      have h₁ := opposite hab
      have h₂ := opposite (g.toHom.map_adj hab)
      change side (g a) ≠ side (g b) at h₂
      have aux : ∀ a b c d : Bool, a ≠ b → c ≠ d → (d=b ↔ c=a) := by decide
      exact aux _ _ _ _ h₁ h₂
  by_cases h : side (g z) = side z
  · left
    have hp : ∀ x : P, ∃ y, g (.inl x) = Sum.inl y := by
      intro x
      have hs := (eq (.inl x)).mpr h
      cases he : g (.inl x) with
      | inl y => exact ⟨y,rfl⟩
      | inr m => rw [he] at hs; cases hs
    have hl : ∀ i : L, ∃ j, g (.inr i) = Sum.inr j := by
      intro i
      have hs := (eq (.inr i)).mpr h
      cases he : g (.inr i) with
      | inl y => rw [he] at hs; cases hs
      | inr m => exact ⟨m,rfl⟩
    choose p ep using hp
    choose l el using hl
    refine ⟨p,l,fun x y e => Sum.inl.inj (g.injective ?_),
      fun i j e => Sum.inr.inj (g.injective ?_),?_⟩
    · change g (.inl x) = g (.inl y)
      rw [ep,ep,e]
    · change g (.inr i) = g (.inr j)
      rw [el,el,e]
    · intro x i hxi
      have he : (graph J).Adj (g (.inl x)) (g (.inr i)) := g.toHom.map_adj hxi
      rw [ep,el] at he
      exact he
  · right
    have hp : ∀ x : P, ∃ y, g (.inl x) = Sum.inr y := by
      intro x
      have hs := mt (eq (.inl x)).mp h
      cases he : g (.inl x) with
      | inl y => rw [he] at hs; exact False.elim (hs rfl)
      | inr m => exact ⟨m,rfl⟩
    have hl : ∀ i : L, ∃ j, g (.inr i) = Sum.inl j := by
      intro i
      have hs := mt (eq (.inr i)).mp h
      cases he : g (.inr i) with
      | inl y => exact ⟨y,rfl⟩
      | inr m => rw [he] at hs; exact False.elim (hs rfl)
    choose p ep using hp
    choose l el using hl
    refine ⟨p,l,fun x y e => Sum.inl.inj (g.injective ?_),
      fun i j e => Sum.inr.inj (g.injective ?_),?_⟩
    · change g (.inl x) = g (.inl y)
      rw [ep,ep,e]
    · change g (.inr i) = g (.inr j)
      rw [el,el,e]
    · intro x i hxi
      have he : (graph J).Adj (g (.inl x)) (g (.inr i)) := g.toHom.map_adj hxi
      rw [ep,el] at he
      exact he

end Turaudit.Inc
namespace Turaudit.PG
open Module
variable {K V P L Q M : Type*} [Field K] [AddCommGroup V] [Module K V]

def Reps.dual (r : Reps K V P L) : Reps K (Dual K V) L P where
  pt := r.ln
  ln := fun x => Dual.eval K V (r.pt x)
  pt0 := r.ln0
  ln0 := fun x e => r.pt0 x ((Module.eval_apply_eq_zero_iff K _).mp e)
  pt_inj := r.ln_inj
  ln_inj x y a h := r.pt_inj x y a (Module.eval_apply_injective K (by rw [map_smul,h]))

def Reps.restrict (r : Reps K V P L) (p : Q → P) (l : M → L)
    (hp : Function.Injective p) (hl : Function.Injective l) : Reps K V Q M where
  pt := r.pt ∘ p
  ln := r.ln ∘ l
  pt0 := fun x => r.pt0 (p x)
  ln0 := fun x => r.ln0 (l x)
  pt_inj x y a h := hp (r.pt_inj (p x) (p y) a h)
  ln_inj x y a h := hl (r.ln_inj (l x) (l y) a h)

end Turaudit.PG
