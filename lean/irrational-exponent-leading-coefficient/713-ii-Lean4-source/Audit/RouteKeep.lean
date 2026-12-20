module

public import Audit.RouteDefects

/-! Delete rows only once, against all four deficiencies. Each surviving row is measured relative to the original common domain, while the final label test uses the retained domain. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Routing
open Selector Finset Transport Matching Boards Real Filter
open scoped Classical
variable {V : Type*} {A Z S : Finset V} {E F Y : Finset (V × V)} {N θ : ℝ}
    {C : Comp V} {i : Bool} {D : Finset (Finset (V × V))} {U : Bool → V → V} {T : V → V}
    {x y z : V}
variable {L : Type*}
variable {P : Bool → Labels.Partial V L}

def row (S : Finset V) (E : Finset (V × V)) (x : V) := S.filter fun y => (x,y)∈E
def kept (S : Finset V) (E : Finset (V × V)) :=
  S.filter fun x => 100*(row S E x).card ≤ S.card

theorem subset_kept : kept S E ⊆ S := filter_subset _ _

theorem half (h : 200*E.card ≤ S.card^2) : S.card ≤ 2*(kept S E).card := by
  by_cases hh : S.card=0
  · omega
  let R := S \ kept S E
  have hs : Pairing.choices R (row S E) ⊆ E :=
    fun _ hp => (on_filter.mp (Pairing.mem_choices.mp hp).2).2
  have hr (x) (hx : x∈R) : S.card ≤ 100*(row S E x).card := by
    obtain ⟨hx,he⟩ := mem_sdiff.mp hx
    exact (not_le.mp (show ¬100*(row S E x).card ≤ S.card from
      fun h => he (on_filter.mpr ⟨hx,h⟩))).le
  have hd := sum_le_sum (s:=R) hr
  rw [sum_const,smul_eq_mul,← mul_sum,← Pairing.card_choices] at hd
  have he : 2*R.card ≤ S.card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hh)
    rw [mul_assoc,← sq]
    have hc := card_le_card hs
    omega
  have hc : R.card + (kept S E).card = S.card := card_sdiff_add_card_eq_card subset_kept
  omega

theorem Large.missing (h : Large N) (hs : baseSize N ≤ (S.card:ℝ))
    (he : (E.card:ℝ) ≤ 8*needSize N fullCut) : 200*E.card ≤ S.card^2 := by
  have hp : 0≤baseSize N := rpow_nonneg h.pos.le _
  have ht := pow_le_pow_left₀ hp hs 2
  have hn : 1600*needSize N fullCut < (baseSize N)^2 := by
    unfold baseSize
    rw [← rpow_mul_natCast h.pos.le]
    exact h.gain (by norm_num) (by norm_num [fullCut,epsilon])
  have hu : 200*(E.card:ℝ) ≤ (S.card:ℝ)^2 := by linarith only [ht,he,hn]
  exact_mod_cast hu

theorem Large.final (h : Large N) (hs : baseSize N ≤ (S.card:ℝ))
    (he : (E.card:ℝ) ≤ 8*needSize N fullCut) :
    finalSize N ≤ ((kept S E).card:ℝ) := by
  have hu : (S.card:ℝ) ≤ 2*((kept S E).card:ℝ) := by exact_mod_cast half (h.missing hs he)
  have hn : 2*finalSize N < baseSize N := h.gain (by norm_num) (by norm_num [epsilon])
  linarith only [hs,hu,hn]

end Turaudit.Routing
