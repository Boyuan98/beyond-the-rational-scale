module

public import Audit.LeafPick

/-! Each main line loses at most four neighbours on the frame and at most q for each of its three entries. For a surviving point each fixed entry determines at most one main line. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LeafSupply
open SimpleGraph Finset Transport Boards Real Filter
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale}
    {T : Tables s G q} {N h b₀ : ℝ} {A B P L F : Finset W} {x y z a b j : W}
variable {u v : Cell W} {e f : Leaf W} {J I : Finset (Leaf W)}

def outside (T : Tables s G q) (x : W) := ∀ d, ¬G.Adj x (T.frame d)

structure Eligible (T : Tables s G q) (e : Leaf W) (x : W) : Prop where
  onLine : G.Adj x (main T e)
  clear : outside T x
  light : ∀ z, Wire.member z (triple T e.1) → Boards.light G z x

def locations (T : Tables s G q) (e : Leaf W) := univ.filter (Eligible T e)

theorem at_place : x∈locations T e ↔ Eligible T e x := by
  simp only [locations,mem_filter,mem_univ,true_and]

theorem frame_count : Fintype.card Wire.Frame=4 := by decide

def across (T : Tables s G q) (j : W) (d : Wire.Frame) :=
  G.neighborFinset j ∩ G.neighborFinset (T.frame d)

theorem on_frame (hj : j ∈ T.B.pool) : (univ.biUnion (across T j)).card ≤ 4 := by
  apply (card_biUnion_le (s:=univ) (t:=across T j)).trans
  have he (d) (_ : d∈(univ : Finset Wire.Frame)) : (across T j d).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hf⟩ := mem_inter.mp hx
    obtain ⟨hy,hg⟩ := mem_inter.mp hy
    exact (Tables.frame_light hj d).unique ((G.mem_neighborFinset _ _).mp hf)
      ((G.mem_neighborFinset _ _).mp hx) ((G.mem_neighborFinset _ _).mp hg)
      ((G.mem_neighborFinset _ _).mp hy)
  simpa [frame_count] using sum_le_card_nsmul _ _ _ he

theorem kept_degree (he : e∈leaves T A a) :
    G.degree (main T e) ≤ (locations T e).card + (4+3*q) := by
  let F := univ.biUnion (across T (main T e))
  let D := fun z => Low.excluded G 2 z (main T e)
  let U := D (first e) ∪ D (right e) ∪ D (colour T e)
  have hf : F.card ≤ 4 := on_frame (in_pool (main_cell he))
  have hd (z) (hz : Wire.member z (triple T e.1)) : (D z).card ≤ q :=
    Tables.charge (cell_iff.mp (main_cell he)).2 hz
  have hu : U.card ≤ 3*q := by
    refine FinCount.three_loss (h:=Subset.refl U) ?_ ?_ ?_
    · exact hd _ (.inl rfl)
    · exact hd _ (.inr (.inl rfl))
    · exact hd _ (.inr (.inr rfl))
  have hs : G.neighborFinset (main T e) ⊆ locations T e ∪ (F ∪ U) := by
    intro x hx
    by_cases hb : x∈F ∪ U
    · exact mem_union_right _ hb
    apply mem_union_left
    refine at_place.mpr ⟨((G.mem_neighborFinset _ _).mp hx).symm,?_,?_⟩
    · intro d had
      exact hb (mem_union_left _ (mem_biUnion.mpr ⟨d,mem_univ _,
        mem_inter.mpr ⟨hx,(G.mem_neighborFinset _ _).mpr had.symm⟩⟩))
    · intro z hz he
      have hg : x∈D z := on_filter.mpr ⟨hx,he⟩
      apply hb
      apply mem_union_right
      rcases hz with rfl|rfl|rfl
      · exact mem_union_left _ (mem_union_left _ hg)
      · exact mem_union_left _ (mem_union_right _ hg)
      · exact mem_union_right _ hg
  rw [← G.card_neighborFinset_eq_degree]
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add hf hu)) _))

end Turaudit.LeafSupply
