module

public import Audit.MatchChain

/-! A deterministic replacement for random representatives. Each half of a walk must avoid a fixed forbidden set and its own other word. A third of a fibre is the uniform risk cutoff. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
variable {P V W : Type*} {K : ℕ} {U : P → Finset (Spell W)} {E : Finset P}
    {x y z a b : P} {S : Finset W} {w u v t : Spell W} {H L R : ℝ}
variable {B : ℝ}

def edge (U : P → Finset (Spell W)) (E : Finset P) (L : ℝ) (x a : P) :=
  x ∈ E ∧ a ∈ E ∧ L ≤ ((common U x a).card:ℝ)

theorem symm (h : edge U E L x a) : edge U E L a x := by
  rw [edge,common_symm]
  exact ⟨h.2.1,h.1,h.2.2⟩

def risk (U : P → Finset (Spell W)) (x a : P) (S : Finset W) :=
  (common U x a).card ≤ 3*((common U x a).filter (hits S)).card

theorem risk_symm (U : P → Finset (Spell W)) (x a : P) (S : Finset W) :
    risk U x a S ↔ risk U a x S := by
  unfold risk
  rw [common_symm]

def risks (U : P → Finset (Spell W)) (E : Finset P) (L : ℝ) (x : P) (S : Finset W) :=
  E.filter fun a => edge U E L x a ∧ risk U x a S

def Local (U : P → Finset (Spell W)) (E : Finset P) (L : ℝ) (K : ℕ) (B : ℝ) :=
  ∀ x ∈ E, ∀ S : Finset W, S.card ≤ K+8 → ((risks U E L x S).card:ℝ) ≤ B

def clash (U : P → Finset (Spell W)) (x a z : P) :=
  (common U x a).card ≤ 3*((common U x a).filter (fun w => risk U a z (cols w))).card

theorem avoid_two {D : Finset (Spell W)} {f g : Spell W → Prop}
    (hf : ¬D.card ≤ 3*(D.filter f).card) (hg : ¬D.card ≤ 3*(D.filter g).card) :
    ∃ w ∈ D, ¬f w ∧ ¬g w := by
  by_contra! he
  have hs : D ⊆ D.filter f ∪ D.filter g := by
    intro w hw
    by_cases h : f w
    · exact mem_union_left _ (on_filter.mpr ⟨hw,h⟩)
    exact mem_union_right _ (on_filter.mpr ⟨hw,he w hw h⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  omega

theorem two_fresh (hu : ¬ risk U x a S) (hv : ¬ risk U z a S) (hc : ¬ clash U x a z) :
    ∃ u v, u ∈ common U x a ∧ v ∈ common U z a ∧
    Disjoint (cols u) S ∧ Disjoint (cols v) S ∧ Disjoint (cols u) (cols v) := by
  obtain ⟨u,hu,he,hg⟩ := avoid_two (D:=common U x a) (f:=hits S)
    (g:=fun w => risk U a z (cols w)) hu hc
  have hh := mt (risk_symm U z a (cols u)).mp hg
  obtain ⟨v,hv,hf,hj⟩ := avoid_two (D:=common U z a) (f:=hits S) (g:=hits (cols u)) hv hh
  exact ⟨u,v,hu,hv,fresh_iff.mp he,fresh_iff.mp hf,(fresh_iff.mp hj).symm⟩

end Turaudit.Matching
