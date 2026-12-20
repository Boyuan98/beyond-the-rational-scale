module

public import Audit.MatchRisk

/-! Repeated values cause no exception. First hold the word on the first link fixed, and count central positions where it substantially interferes with the other link. Then reverse the two sums. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
variable {P V W : Type*} {K : ℕ} {U : P → Finset (Spell W)} {E : Finset P}
    {x y z a b : P} {S : Finset W} {w u v t : Spell W} {H L R : ℝ}
variable {B : ℝ}

theorem flip_le {A C : Type*} {D : Finset A} {F : A → Finset C}
    {J : Finset C} {G : C → Finset A} {r : ℝ}
    (hf : ∀ a ∈ D, ∀ c ∈ F a, c ∈ J ∧ a ∈ G c)
    (hg : ∀ c ∈ J, ((G c).card:ℝ) ≤ r) :
    ((choices D F).card:ℝ) ≤ J.card*r := by
  apply le_trans _ (choice_le hg)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
  rintro ⟨a,c⟩ h
  obtain ⟨ha,hc⟩ := mem_choices.mp h
  exact mem_choices.mpr (hf a ha c hc)

def clashes (U : P → Finset (Spell W)) (E : Finset P) (L : ℝ) (x a : P) :=
  E.filter fun z => edge U E L x a ∧ edge U E L a z ∧ clash U x a z

theorem Local.clash_count (hl : Local U E L K B) (hp : 0<L) (hb : 0 ≤ B) (x a : P) :
    ((clashes U E L x a).card:ℝ) ≤ 3*B := by
  by_cases ha : edge U E L x a
  · let D := common U x a
    let F := fun z => D.filter (fun w => risk U a z (cols w))
    let C := clashes U E L x a
    have hu : ((choices C F).card:ℝ) ≤ D.card*B := by
      refine flip_le (G:=fun w => risks U E L a (cols w)) ?_ ?_
      · intro z hz w hw
        obtain ⟨he,_,ha,_⟩ := on_filter.mp hz
        obtain ⟨hw,hr⟩ := on_filter.mp hw
        exact ⟨hw,on_filter.mpr ⟨he,ha,hr⟩⟩
      · intro w _
        exact hl a ha.2.1 _ ((col_size w).trans (by omega))
    have hd : 0 < (D.card:ℝ) := hp.trans_le ha.2.2
    have hh (z) (hz : z ∈ C) : (D.card:ℝ)/3 ≤ ((F z).card:ℝ) := by
      have hf : (D.card:ℝ) ≤ 3*((F z).card:ℝ) := by
        exact_mod_cast (show D.card ≤ 3*(F z).card from (on_filter.mp hz).2.2.2)
      linarith
    have he := (choice_ge hh).trans hu
    exact (mul_le_mul_iff_left₀ hd).mp (by change (C.card:ℝ)*_ ≤ _; linarith)
  have he : clashes U E L x a = ∅ := eq_empty_of_forall_notMem fun z hz =>
    ha (on_filter.mp hz).2.1
  rw [he,card_empty,Nat.cast_zero]
  positivity

def conflict (U : P → Finset (Spell W)) (E : Finset P) (L : ℝ) (x z : P) :=
  E.filter fun a => z ∈ clashes U E L x a

theorem Local.conflict_count (hl : Local U E L K B) (hp : 0<L) (hb : 0 ≤ B)
    (x : P) (C : Finset P) :
    ((choices C (conflict U E L x)).card:ℝ) ≤ (E.card:ℝ)*(3*B) := by
  refine flip_le (G:=clashes U E L x) ?_ (fun a _ => hl.clash_count hp hb x a)
  exact fun _ _ _ ha => on_filter.mp ha

end Turaudit.Matching
