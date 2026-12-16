module

public import Audit.MatchEnergy

/-! A direct dichotomy. It is harmless to retain all large edges in the adjacency count as well. If a large hub does not work, enough threshold edges must remain. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
variable {P V W : Type*} {K : ℕ} {U : P → Finset (Spell W)} {E : Finset P}
    {x y z a b : P} {S : Finset W} {w u v t : Spell W} {H L R : ℝ}
variable {B : ℝ}

theorem triple_bound (U : P → Finset (Spell W)) (E : Finset P) (hl : 0 ≤ L) (hr : 0 ≤ R) :
    ((triples U E).card:ℝ) ≤ (E.card:ℝ)^2*L +
      ((choices E (near U E L)).card:ℝ)*R + ((choices (choices E U) (partners U E R)).card:ℝ) := by
  let D := choices (E ×ˢ E) (thin U L)
  let F := choices (choices E (near U E L)) (thin U R)
  have hm : triples U E ⊆ D ∪ F ∪ thick U E R := by
    rintro ⟨⟨x,y⟩,w⟩ hw
    obtain ⟨⟨hx,hy⟩,hu⟩ := triple_iff.mp hw
    have he := common_iff.mpr hu
    by_cases h₁ : ((common U x y).card:ℝ) < L
    · apply mem_union_left
      apply mem_union_left
      exact mem_choices.mpr ⟨mem_product.mpr ⟨hx,hy⟩,by simpa [thin,h₁] using he⟩
    have ha : (x,y) ∈ choices E (near U E L) :=
      mem_choices.mpr ⟨hx,on_filter.mpr ⟨hy,hx,hy,le_of_not_gt h₁⟩⟩
    by_cases h₂ : ((common U x y).card:ℝ) < R
    · exact mem_union_left _ (mem_union_right _ (mem_choices.mpr ⟨ha,by simpa [thin,h₂] using he⟩))
    have hb : (x,y) ∈ choices E (near U E R) :=
      mem_choices.mpr ⟨hx,on_filter.mpr ⟨hy,hx,hy,le_of_not_gt h₂⟩⟩
    exact mem_union_right _ (mem_choices.mpr ⟨hb,he⟩)
  have hu : ((triples U E).card:ℝ) ≤ (D.card:ℝ) + (F.card:ℝ) +
      ((choices (choices E U) (partners U E R)).card:ℝ) := by
    exact_mod_cast (card_le_card hm).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le D F) (thick_count U E R)))
  have he := choice_le (R:=E ×ˢ E) (F:=thin U L) (fun e _ => thin_count U hl e)
  rw [card_product,Nat.cast_mul,← sq] at he
  exact hu.trans (add_le_add_left (add_le_add he
    (choice_le (fun e _ => thin_count U hr e))) _)

theorem Control.total (h : Control U E H) : ((choices E U).card:ℝ) ≤ H^5 := by
  apply le_trans (choice_le h.names)
  exact (mul_le_mul_of_nonneg_right h.count (pow_nonneg h.pos.le 3)).trans_eq (by ring)

theorem Control.either (h : Control U E H) {M j : ℝ}
    (hl : 0≤L) (hr : 0≤R) (hm : 0≤M)
    (he : H^4*(H^4*L+j*R+H^5*M) < ((choices E U).card:ℝ)^2) :
    (∃ a ∈ choices E U, M ≤ ((partners U E R a).card:ℝ)) ∨
      j ≤ ((choices E (near U E L)).card:ℝ) := by
  by_contra! hf
  obtain ⟨ha,hb⟩ := hf
  have hc : ((choices (choices E U) (partners U E R)).card:ℝ) ≤ H^5*M :=
    (choice_le fun a he => (ha a he).le).trans (mul_le_mul_of_nonneg_right h.total hm)
  have hd : (E.card:ℝ)^2 ≤ H^4 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h.count 2).trans_eq (by ring)
  exact he.not_ge (h.energy.trans (mul_le_mul_of_nonneg_left
    ((triple_bound U E hl hr).trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right hd hl) (mul_le_mul_of_nonneg_right hb.le hr)) hc))
    (by positivity)))

end Turaudit.Matching
