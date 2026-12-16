module

public import Audit.LeafFresh

/-! A common loss estimate for the two pruning steps. The number of vertices used in the charge is the order bound, not a product of the sizes of the two sides. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LeafSupply
open SimpleGraph Finset Transport Boards Real Filter
open scoped Classical
open Pairing
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale}
    {T : Tables s G q} {N h b₀ : ℝ} {A B P L F : Finset W} {x y z a b j : W}
variable {u v : Cell W} {e f : Leaf W} {J I : Finset (Leaf W)}
variable {D : Type*} {S : Finset D} {g : D → Finset W} {t : ℝ}

theorem loss (hp : ∀ x∉P, ((S.filter (fun u => x ∈ g u)).card:ℝ) ≤ t) (ht : 0≤t) :
    ((choices S (fun e => g e \ P)).card:ℝ) ≤ (Fintype.card W:ℝ)*t := by
  let H := fun x => if x∈P then ∅ else S.filter (fun u => x ∈ g u)
  rw [← card_univ]
  apply Matching.flip_le (G:=H)
  · intro e he x hx
    obtain ⟨hx,hf⟩ := mem_sdiff.mp hx
    refine ⟨mem_univ _,?_⟩
    rw [show H x = _ from ite_eq_right hf]
    exact on_filter.mpr ⟨he,hx⟩
  · intro x _
    unfold H
    split
    · simpa using ht
    · exact hp x ‹_›

def points (T : Tables s G q) (J : Finset (Leaf W)) (t : ℝ) :=
  univ.filter fun x => t ≤ ((through T J x).card:ℝ)

def near (G : SimpleGraph W) (P : Finset W) (j : W) := P.filter (G.Adj j)

def lines (G : SimpleGraph W) (P : Finset W) (t : ℝ) :=
  univ.filter fun j => t ≤ ((near G P j).card:ℝ)

theorem point_iff : x∈points T J t ↔ t ≤ ((through T J x).card:ℝ) := by
  simp only [points,mem_filter,mem_univ,true_and]

omit [Fintype W] in
theorem near_iff : x∈near G P j ↔ x∈P ∧ G.Adj j x := on_filter

theorem line_iff : j∈lines G P t ↔ t ≤ ((near G P j).card:ℝ) := by
  simp only [lines,mem_filter,mem_univ,true_and]

theorem point_loss (T : Tables s G q) (J : Finset (Leaf W)) (ht : 0≤t) :
    ((choices J (fun e => locations T e \ points T J t)).card:ℝ) ≤ (Fintype.card W:ℝ)*t := by
  apply loss _ ht
  intro x hx
  have he : J.filter (fun e => x ∈ locations T e) = through T J x := by
    ext e
    rw [mem_filter,at_place,through_iff]
  rw [he]
  exact (lt_of_not_ge (mt point_iff.mpr hx)).le

theorem line_loss (G : SimpleGraph W) (P : Finset W) (ht : 0≤t) :
    ((choices P (fun x => G.neighborFinset x \ lines G P t)).card:ℝ) ≤
      (Fintype.card W:ℝ)*t := by
  apply loss _ ht
  intro j hj
  have he : P.filter (fun x => j ∈ G.neighborFinset x) = near G P j := by
    ext x
    rw [mem_filter,mem_neighborFinset,near_iff]
    exact and_congr_right' (G.adj_comm _ _)
  rw [he]
  exact (lt_of_not_ge (mt line_iff.mpr hj)).le

end Turaudit.LeafSupply
