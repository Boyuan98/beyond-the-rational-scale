module

public import Audit.MatchAverage
public import Audit.MatchCentre

/-! A comparable family with repetitions allowed. The edge relation is uncoloured. The test on both halves is enforced only after extracting a common set of central positions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
open Boards
variable {P V W : Type*} {K : ℕ} {U : P → Finset (Spell W)} {E : Finset P}
    {x y z a b : P} {S : Finset W} {w u v t : Spell W} {H L R : ℝ}
variable {B : ℝ}

theorem drc_nat [Fintype P] {r t : ℕ} (hl : Local U E L K B) (hp : 0<L) (hb : 0 ≤ B)
    (hd : E.card*(E.card*(2*r)^2 + 32*(E.card^2*t)) < (choices E (near U E L)).card^2)
    (ht : 4*B ≤ t) (h : 12*(E.card:ℝ)*B < (r:ℝ)*t) :
    ∃ Y ⊆ E, r ≤ Y.card ∧ Clique U K Y := by
  let A := square U E L
  obtain ⟨I,hi,hr,hh⟩ := sample_count (A:=A) (t:=t) (r:=2*r) rfl hd
  let Y := A.kept I t
  have hy : Y ⊆ E := (filter_subset _ _).trans hi
  refine ⟨Y,hy,Nat.le_of_mul_le_mul_left (hr.trans (Latin.keep_half hh)) (by decide),?_⟩
  intro x hx y hy'
  apply hl.join (M:=A.middle I t x y) hp hb (hy hx) (hy hy')
    (sdiff_subset.trans hi) _ _ ht h
  · exact_mod_cast Nat.le_of_mul_le_mul_left (hr.trans (Latin.middle_count hx hy')) (by decide)
  · intro z hz
    obtain ⟨_,hx',hy'⟩ := Latin.middle_ok hz
    exact ⟨Nat.cast_le.mpr hx',Nat.cast_le.mpr hy'⟩

theorem ceil_le {r : ℝ} (hr : 1≤r) : (⌈r⌉₊:ℝ) ≤ 2*r := by
  linarith only [hr,Nat.ceil_lt_add_one (show 0≤r by linarith)]

theorem drc [Fintype P] {r t j : ℝ} (hl : Local U E L K B) (hp : 0<L) (hb : 0 ≤ B)
    (hr : 1≤r) (ht : 1≤t) (hj : 0<j)
    (hd : j ≤ ((choices E (near U E L)).card:ℝ)) (h₁ : 16*E.card*r ≤ j)
    (h₂ : 128*(E.card:ℝ)^3*t ≤ j^2) (htb : 4*B ≤ t) (h : 12*(E.card:ℝ)*B < r*t) :
    ∃ Y ⊆ E, r ≤ (Y.card:ℝ) ∧ Clique U K Y := by
  have h₃ : 4*(E.card:ℝ)*(2*⌈r⌉₊) ≤ j := by
    linarith only [h₁,mul_le_mul_of_nonneg_left (ceil_le hr) (Nat.cast_nonneg E.card)]
  have h₄ : 64*(E.card:ℝ)^3*⌈t⌉₊ ≤ j^2 := by
    linarith only [h₂,mul_le_mul_of_nonneg_left (ceil_le ht) (show 0≤(E.card:ℝ)^3 by positivity)]
  have hc := (room_sq (Nat.cast_nonneg _) (by positivity) hj h₃ h₄).trans_le
    (pow_le_pow_left₀ hj.le hd 2)
  have hh := h.trans_le (mul_le_mul (Nat.le_ceil r) (Nat.le_ceil t) (by linarith) (by positivity))
  obtain ⟨Y,hy,ha,hb⟩ := drc_nat (r:=⌈r⌉₊) (t:=⌈t⌉₊) hl hp hb (by exact_mod_cast hc)
    (htb.trans (Nat.le_ceil t)) hh
  exact ⟨Y,hy,(Nat.le_ceil _).trans (Nat.cast_le.mpr ha),hb⟩

end Turaudit.Matching
