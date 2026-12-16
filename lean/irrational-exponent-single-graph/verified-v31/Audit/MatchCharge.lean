module

public import Audit.MatchDrc

/-! Obtain the local risk bound for the comparison graph. The word fixes the other coordinate when a start is prescribed. The estimate also holds with loops included. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
variable {P V W : Type*} {K : ℕ} {U : P → Finset (Spell W)} {E : Finset P}
    {x y z a b : P} {S : Finset W} {w u v t : Spell W} {H L R : ℝ}
variable {B : ℝ}

def users (U : P → Finset (Spell W)) (E : Finset P) (w : Spell W) :=
  E.filter fun x => w ∈ U x

structure Control (U : P → Finset (Spell W)) (E : Finset P) (H : ℝ) : Prop where
  pos : 0 < H
  count : (E.card:ℝ) ≤ H^2
  stock : ((E.biUnion U).card:ℝ) ≤ H^4
  names : ∀ x∈E, ((U x).card:ℝ) ≤ H^3
  width : ∀ w, ((users U E w).card:ℝ) ≤ H
  hit : ∀ x∈E, ∀ S, (((U x).filter (hits S)).card:ℝ) ≤ 4*S.card*H^2

theorem Control.risk_count (h : Control U E H) (hx : x ∈ E) (L : ℝ) (S : Finset W) :
    ((risks U E L x S).card:ℝ)*L ≤ 12*S.card*H^3 := by
  let R := risks U E L x S
  let A := (U x).filter (hits S)
  let F := fun a => (common U x a).filter (hits S)
  have hu : ((choices R F).card:ℝ) ≤ (A.card:ℝ)*H := by
    refine flip_le (G:=users U E) ?_ (fun w _ => h.width w)
    intro a ha w hw
    obtain ⟨hw,he⟩ := on_filter.mp hw
    obtain ⟨h₁,h₂⟩ := common_iff.mp hw
    exact ⟨on_filter.mpr ⟨h₁,he⟩,on_filter.mpr ⟨(on_filter.mp ha).1,h₂⟩⟩
  have he (a) (ha : a∈R) : L/3 ≤ ((F a).card:ℝ) := by
    obtain ⟨_,he,hr⟩ := on_filter.mp ha
    have hc : ((common U x a).card:ℝ) ≤ 3*((F a).card:ℝ) := by
      exact_mod_cast (show (common U x a).card ≤ 3*(F a).card from hr)
    linarith only [hc,he.2.2]
  have hf := (choice_ge he).trans (hu.trans
    (mul_le_mul_of_nonneg_right (h.hit x hx S) h.pos.le))
  linarith only [hf]

theorem Control.local_ok (h : Control U E H) (hl : 0<L)
    (hb : 12*((K:ℝ)+8)*H^3 ≤ B*L) : Local U E L K B := by
  intro x hx S hs
  have hf : (S.card:ℝ) ≤ K+8 := by exact_mod_cast hs
  apply (mul_le_mul_iff_left₀ hl).mp
  apply le_trans (h.risk_count hx L S)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num))
    (pow_nonneg h.pos.le 3)).trans hb

end Turaudit.Matching
