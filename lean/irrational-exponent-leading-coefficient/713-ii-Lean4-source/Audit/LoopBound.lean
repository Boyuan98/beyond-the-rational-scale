module

public import Audit.LoopBlock

/-! Quantitative contrapositive of the walk argument for unit weights.
An upper bound on the *original* label counts passes to every subgraph. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset Darts
open scoped Classical

def Ready (m : ℕ) (ρ M : ℝ) :=
  ∀ t : ℕ, (t:ℝ) ≤ 2*M → (2*((2*(m+1):ℕ):ℝ)^2*(3*ρ))^(m+1)*(t:ℝ) < 1

theorem Ready.relax {m : ℕ} {ρ M M' : ℝ} (h : Ready m ρ M) (le : M' ≤ M) : Ready m ρ M' :=
  fun t ht => h t (ht.trans (mul_le_mul_of_nonneg_left le (by norm_num)))

variable {X I : Type*} {T : Finset (Edge X I)} {m : ℕ} {ρ M B : ℝ}

structure Tickets (T : Finset (Edge X I)) (M B : ℝ) : Prop where
  states : ∀ b, ((T.image (state b)).card:ℝ) ≤ M
  edge : ∀ b s u, ((withEdge T b s u).card:ℝ) ≤ B
  next : ∀ b s x, ((withNext T b s x).card:ℝ) ≤ B

theorem Tickets.mono (h : Tickets T M B) {S : Finset (Edge X I)} (sub : S ⊆ T) : Tickets S M B :=
  ⟨fun b => (Nat.cast_le.mpr (card_le_card (image_mono _ sub))).trans (h.states b),
    fun b s u => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans (h.edge b s u),
    fun b s x => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans (h.next b s x)⟩

theorem Tickets.limit [Fintype X] [Fintype I] (h : Tickets T M B) (hr : 0 < ρ)
    (hm : 0 ≤ M) (hb : 0 ≤ B) (hw : Ready m ρ M)
    (hc : ∀ e ∈ T, separated e) (hn : ¬ Loop table T (2*(m+1))) :
    (T.card:ℝ) ≤ 10*M*(B/ρ) := by
  by_contra! hbig
  have hd := div_nonneg hb hr.le
  have hpos : 0 < (T.card:ℝ) := lt_of_le_of_lt (by positivity) hbig
  have npos : 0 < T.card := by exact_mod_cast hpos
  have charge : ∀ b, 10*((T.image (state b)).card:ℝ)*(B/ρ) ≤ T.card := fun b =>
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.states b)
      (by norm_num : (0:ℝ) ≤ 10)) hd).trans hbig.le
  obtain ⟨S,hs,hne,_,hdg⟩ := core (Subset.refl T) npos (by omega) hd charge
  have ht := h.mono hs
  have hv : Valid table S := ⟨fun _ _ => zero_lt_one,fun _ he => hc _ (hs he)⟩
  have hl : LabelControl S ρ := by
    intro b s hx
    have hu := (div_le_iff₀ hr).mp (hdg b s hx)
    rw [mul_comm] at hu
    exact ⟨fun i => (ht.edge b s i).trans hu,fun x => (ht.next b s x).trans hu⟩
  exact hn (loop_mono _ hs (loop table S hv (rare S hl) hne (by norm_num)
    hr.le _ (hw _ (size S ht.states))))

end Turaudit.Pairing
