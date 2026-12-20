module

public import Audit.LeafPrune

/-! The root pools and the local avoidance needed for tree placement. A line root with positive degree into the point pool is automatically off the frame. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LeafSupply
open SimpleGraph Finset Transport Boards Real Filter
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale}
    {T : Tables s G q} {N h b₀ : ℝ} {A B P L F : Finset W} {x y z a b j : W}
variable {u v : Cell W} {e f : Leaf W} {J I : Finset (Leaf W)}
variable {t : ℝ}

theorem off (ht : 0<t) (hx : x∈points T J t) : outside T x := by
  have he : 0 < (through T J x).card := by exact_mod_cast ht.trans_le (point_iff.mp hx)
  obtain ⟨e,he⟩ := card_pos.mp he
  exact (through_iff.mp he).2.clear

theorem line_off (ht : 0<t) (hj : j∈lines G (points T J t) t) (d : Wire.Frame) :
    T.frame d≠j := by
  have he : 0 < (near G (points T J t) j).card := by exact_mod_cast ht.trans_le (line_iff.mp hj)
  obtain ⟨x,hx⟩ := card_pos.mp he
  obtain ⟨hx,ha⟩ := near_iff.mp hx
  exact fun he => off ht hx d (he.symm ▸ ha.symm)

theorem fresh_leaf (hx : x∈points T (leaves T A a) t)
    (hf : 6*(F.card:ℝ)<t) :
    ∃ e∈leaves T A a, Eligible T e x ∧ ∀ d, fields T d e∉F := by
  have hh : Fintype.card (Fin 6)*F.card < (through T (leaves T A a) x).card := by
    rw [Fintype.card_fin]
    exact_mod_cast hf.trans_le (point_iff.mp hx)
  obtain ⟨e,he,hh⟩ := avoid (field_inj T A a x) hh
  exact ⟨e,(through_iff.mp he).1,(through_iff.mp he).2,hh⟩

theorem fresh_point (hj : j∈lines G P t) (hf : (F.card:ℝ)<t) :
    ∃ x∈P, G.Adj x j ∧ x∉F := by
  have hh : F.card < (near G P j).card := by exact_mod_cast hf.trans_le (line_iff.mp hj)
  obtain ⟨x,hx,hf⟩ := not_subset.mp (mt card_le_card hh.not_ge)
  obtain ⟨hx,ha⟩ := near_iff.mp hx
  exact ⟨x,hx,ha.symm,hf⟩

theorem near_upper (G : SimpleGraph W) (P : Finset W) (j : W) :
    (near G P j).card ≤ G.degree j := by
  rw [← G.card_neighborFinset_eq_degree]
  exact card_le_card fun _ hx => (G.mem_neighborFinset _ _).mpr (near_iff.mp hx).2

end Turaudit.LeafSupply
