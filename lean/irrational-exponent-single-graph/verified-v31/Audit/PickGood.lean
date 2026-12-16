module

public import Audit.PickAtoms

/-! Three rotations charge a repeated row, repeated base or blocked base once at each affected position. The blocking set always uses the original row order. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pick
open Finset SimpleGraph Cubic Rect
open scoped Classical
variable {Ω W : Type*} [Fintype Ω] {G : SimpleGraph W} {x y : Ω → W} {d g K : ℕ}
    {F : Tri W → Finset W}

def clean (x y : Ω → W) (F : Tri W → Finset W) (p : Tri Ω) :=
  distinct (rowTriple x p) ∧ distinct (rowTriple y p) ∧ ¬touches (F (rowTriple x p)) (rowTriple y p)

omit [Fintype Ω] in
theorem rotations {p : Tri Ω} (h₀ : ¬clash x y F p)
    (h₁ : ¬clash x y (F ∘ back) (rot p)) (h₂ : ¬clash x y (F ∘ rot) (back p)) :
    clean x y F p := by
  have hn (b : Tri Ω) (H : Tri W → Finset W) (h : ¬clash x y H b) :
      x b.1≠x b.2.1 ∧ y b.1≠y b.2.1 ∧ y b.1 ∉ H (rowTriple x b) :=
    ⟨fun he => h (.inl he),fun he => h (.inr (.inl he)),fun he => h (.inr (.inr he))⟩
  obtain ⟨ha,hb,hc⟩ := hn _ _ h₀
  obtain ⟨hd,he,hf⟩ := hn _ _ h₁
  obtain ⟨hg,hh,hi⟩ := hn _ _ h₂
  refine ⟨⟨ha,hg.symm,hd⟩,⟨hb,hh.symm,he⟩,?_⟩
  rintro ⟨k,hk⟩
  fin_cases k
  · exact hc hk
  · exact hf hk
  · exact hi hk

theorem turned (h : Glue.Incidences G x y d) (hg : (univ.image x).card ≤ g)
    (hk : ∀ u, (F u).card ≤ K) (R : Tri Ω → Tri Ω) (hr : Function.Injective R) :
    (univ.filter fun p => clash x y F (R p)).card ≤ (Fintype.card Ω)^2*fee d g K := by
  apply le_trans _ (cost h hg hk)
  apply card_le_card_of_injOn R _ hr.injOn
  exact fun p hp => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩

theorem dirty (h : Glue.Incidences G x y d) (hg : (univ.image x).card ≤ g)
    (hk : ∀ u, (F u).card ≤ K) :
    (univ.filter fun p => ¬clean x y F p).card ≤ 3*((Fintype.card Ω)^2*fee d g K) := by
  apply FinCount.three_loss _ (cost h hg hk)
    (turned h hg (F:=F ∘ back) (fun _ => hk _) rot
      (Function.LeftInverse.injective (f:=rot) (g:=back) (fun _ => rfl)))
    (turned h hg (F:=F ∘ rot) (fun _ => hk _) back
      (Function.LeftInverse.injective (f:=back) (g:=rot) (fun _ => rfl)))
  intro p hp
  by_contra he
  simp only [mem_union,mem_filter,mem_univ,true_and,not_or] at he
  exact (mem_filter.mp hp).2 (rotations he.1.1 he.1.2 he.2)

theorem good (h : Glue.Incidences G x y d) (hg : (univ.image x).card ≤ g)
    (hk : ∀ u, (F u).card ≤ K) (hs : 96*fee d g K ≤ Fintype.card Ω)
    (V : Finset (Tri Ω)) (hv : Fintype.card Ω^3 ≤ 16*V.card) :
    Fintype.card Ω^3 ≤ 32*(V.filter (clean x y F)).card := by
  let A := V.filter (clean x y F)
  let B := univ.filter fun p => ¬clean x y F p
  have hu : V ⊆ A ∪ B := by
    intro p hp
    by_cases hh : clean x y F p
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hh⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hm := (card_le_card hu).trans (card_union_le _ _)
  have hh : B.card ≤ 3*((Fintype.card Ω)^2*fee d g K) := dirty h hg hk
  have ht := Nat.mul_le_mul_left (Fintype.card Ω^2) hs
  change _ ≤ 32*A.card
  linarith only [ht,hh,hm,hv]

end Turaudit.Pick
