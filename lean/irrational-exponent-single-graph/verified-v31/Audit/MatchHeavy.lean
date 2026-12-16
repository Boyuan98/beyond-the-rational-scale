module

public import Audit.MatchCharge

/-! For large weights one hub supplies the repeated central pair. The two words need only be common to the same pair and hub, so no third weight estimate is required. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
variable {P V W : Type*} {K : ℕ} {U : P → Finset (Spell W)} {E : Finset P}
    {x y z a b : P} {S : Finset W} {w u v t : Spell W} {H L R : ℝ}
variable {B : ℝ}

def partners (U : P → Finset (Spell W)) (E : Finset P) (R : ℝ) (e : P × Spell W) :=
  (near U E R e.1).filter fun a => e.2∈U a

theorem partner_mem {e : P × Spell W} :
    a ∈ partners U E R e ↔ (a∈E ∧ edge U E R e.1 a) ∧ e.2∈U a := by
  unfold partners near
  simp only [mem_filter]

theorem Control.pick_word (h : Control U E H) (he : edge U E R x z)
    (hk : 4*(K+12:ℝ)*H^2 < R) (hs : S.card ≤ K+12) :
    ∃ w ∈ common U x z, Disjoint (cols w) S := by
  by_contra! ha
  have hl : common U x z ⊆ (U x).filter (hits S) := by
    intro w hw
    exact on_filter.mpr ⟨(common_iff.mp hw).1,of_not_not (mt fresh_iff.mp (ha w hw))⟩
  have hh : (S.card:ℝ) ≤ K+12 := by exact_mod_cast hs
  exact hk.not_ge (he.2.2.trans ((Nat.cast_le.mpr (card_le_card hl)).trans
    ((h.hit x he.1 S).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by norm_num)) (sq_nonneg H)))))

theorem Control.heavy_leg (h : Control U E H) (he : edge U E R z x)
    (hk : 4*(K+12:ℝ)*H^2 < R) : Leg U K x z := by
  intro S hs
  obtain ⟨u,hu,h₁⟩ := h.pick_word he hk (show S.card ≤ K+12 by omega)
  have hh : (S ∪ cols u).card ≤ K+12 :=
    (card_union_le _ _).trans ((Nat.add_le_add hs (col_size u)).trans (by omega))
  obtain ⟨v,hv,h₂⟩ := h.pick_word he hk hh
  obtain ⟨h₃,h₄⟩ := disjoint_union_right.mp h₂
  have hz := (common_iff.mp hv).1
  exact ⟨z,u,v,(common_symm U z x) ▸ hu,common_iff.mpr ⟨hz,hz⟩,h₁,h₃,h₄.symm⟩

theorem Control.hub (h : Control U E H) (hk : 4*(K+12:ℝ)*H^2 < R)
    (e : P × Spell W) : Clique U K (partners U E R e) := by
  intro x hx y hy
  exact ⟨e.1,h.heavy_leg (partner_mem.mp hx).1.2 hk,h.heavy_leg (partner_mem.mp hy).1.2 hk⟩

end Turaudit.Matching
