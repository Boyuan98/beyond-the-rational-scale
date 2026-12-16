module

public import Audit.MatchSwap

/-! One central position works for both halves, even when the forbidden set for the second half depends on the first half. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
variable {P V W : Type*} {K : ℕ} {U : P → Finset (Spell W)} {E : Finset P}
    {x y z a b : P} {S : Finset W} {w u v t : Spell W} {H L R : ℝ}
variable {B : ℝ}

def companions (U : P → Finset (Spell W)) (E : Finset P) (L : ℝ) (x z : P) :=
  E.filter fun a => edge U E L x a ∧ edge U E L z a

theorem Local.leg (hl : Local U E L K B) (hx : x∈E) (hz : z∈E)
    (hh : ((conflict U E L x z).card:ℝ)+2*B < ((companions U E L x z).card:ℝ)) :
    Leg U K x z := by
  intro S hs
  let M := companions U E L x z
  let C := conflict U E L x z
  let F := risks U E L x S
  let G := risks U E L z S
  have ht : ¬ M ⊆ C ∪ (F ∪ G) := by
    intro he
    have hc : (M.card:ℝ) ≤ (C.card:ℝ) + ((F.card:ℝ)+(G.card:ℝ)) := by
      exact_mod_cast (card_le_card he).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) C.card))
    linarith only [hc,hh,hl x hx S hs,hl z hz S hs]
  obtain ⟨a,ha,he⟩ := not_subset.mp ht
  obtain ⟨hm,h₁,h₂⟩ := on_filter.mp ha
  have hu : ¬risk U x a S := fun h =>
    he (mem_union_right _ (mem_union_left _ (on_filter.mpr ⟨hm,h₁,h⟩)))
  have hv : ¬risk U z a S := fun h =>
    he (mem_union_right _ (mem_union_right _ (on_filter.mpr ⟨hm,h₂,h⟩)))
  have hc : ¬clash U x a z := fun h => he
    (mem_union_left _ (on_filter.mpr ⟨hm,on_filter.mpr ⟨hz,h₁,symm h₂,h⟩⟩))
  exact ⟨a,two_fresh hu hv hc⟩

theorem Local.join {M : Finset P} {r t : ℝ}
    (hl : Local U E L K B) (hp : 0<L) (hb : 0 ≤ B) (hx : x∈E) (hy : y∈E)
    (hm : M ⊆ E) (hr : r ≤ M.card)
    (ha : ∀ z∈M, t ≤ (companions U E L x z).card ∧ t ≤ (companions U E L y z).card)
    (ht : 4*B ≤ t) (h : 12*(E.card:ℝ)*B < r*t) : Join U K x y := by
  by_contra he
  have hh (z) (hz : z∈M) : t/2 ≤ ((conflict U E L x z).card:ℝ) +
      ((conflict U E L y z).card:ℝ) := by
    by_contra! h'
    obtain ⟨h₁,h₂⟩ := ha z hz
    have hf : 0 ≤ ((conflict U E L y z).card:ℝ) := Nat.cast_nonneg _
    have hg : 0 ≤ ((conflict U E L x z).card:ℝ) := Nat.cast_nonneg _
    exact he ⟨z,hl.leg hx (hm hz) (by linarith only [ht,h',h₁,hf]),
      hl.leg hy (hm hz) (by linarith only [ht,h',h₂,hg])⟩
  have hc := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← choice_sum,← choice_sum] at hc
  have he := mul_le_mul_of_nonneg_right hr (show (0:ℝ) ≤ t by linarith)
  linarith only [h,he,hc,hl.conflict_count hp hb x M,hl.conflict_count hp hb y M]

end Turaudit.Matching
