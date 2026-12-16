module

public import Audit.MatchControl

/-! Uniform lower bound on usable word incidences. The domain of the matching problem can be selected after the failed pairs are known. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
open SimpleGraph Real Boards
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {N θ b₀ : ℝ}
    {V : Finset W} {x y z : ↥V × ↥V} {E : Finset (↥V × ↥V)} {w : Spell W}

def off {A : Type*} (E : Finset (A × A)) := ∀ p ∈ E, p.1 ≠ p.2

theorem loss_in (hr : Room N K m) (hb : Bounds N b₀ T) (E : Finset (↥V × ↥V)) (i : Bool) :
    ((choices E (fun p => discard T K N i (underlying p))).card:ℝ) ≤
      (high N)^4*dropped N := by
  apply le_trans _ (hr.total_discard hb i univ)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun e => (underlying e.1,e.2))
  · rintro ⟨p,w⟩ h
    exact mem_choices.mpr ⟨mem_univ _,(mem_choices.mp h).2⟩
  · rintro ⟨p,w⟩ _ ⟨r,v⟩ _ he
    exact Prod.ext (underlying_inj V (Prod.mk.inj he).1) (Prod.mk.inj he).2

theorem Window.usages (h : Window N θ K) (hr : Room N K m) (hb : Bounds N b₀ T)
    (hh : pathCount N ≤ (s.M 3 0:ℝ)) (hv : V ⊆ T.V)
    (ho : off E) (he : needSize N θ ≤ (E.card:ℝ)) (i : Bool) :
    budget N θ/2 ≤ ((choices E (book T K N V i)).card:ℝ) := by
  let D := choices E (fun p => discard T K N i (underlying p))
  let B := choices E (book T K N V i)
  let F := fun p : ↥V × ↥V => words T i p.1.val p.2.val
  let A := choices E F
  have ha : A ⊆ D ∪ B := by
    rintro ⟨p,w⟩ ha
    obtain ⟨hp,hw⟩ := mem_choices.mp ha
    by_cases he : underlying p ∈ lost T i w K N
    · exact mem_union_left _ (mem_choices.mpr ⟨hp,on_filter.mpr ⟨hw,he⟩⟩)
    · exact mem_union_right _ (mem_choices.mpr ⟨hp,book_iff.mpr ⟨hw,he⟩⟩)
  have hc : (A.card:ℝ) ≤ (D.card:ℝ)+(B.card:ℝ) := by
    exact_mod_cast (card_le_card ha).trans (card_union_le _ _)
  have hw (p) (hp : p∈E) : pathCount N ≤ ((F p).card:ℝ) :=
    path_min hh i (hv p.1.property) (hv p.2.property) (fun h => ho p hp (Subtype.ext h))
  have hf := h.amount.trans ((mul_le_mul_of_nonneg_right he
    (show 0 ≤ pathCount N from rpow_nonneg h.pos.le _)).trans (choice_ge hw))
  linarith only [hf,hc,h.remove,loss_in hr hb E i]

end Turaudit.Matching
