import KWZ.FamilyGraph

/-! # Every nonempty subgraph has a vertex of degree at most two. -/
namespace KWZ.Family
open SimpleGraph Finset
open scoped Classical

variable {m : ℕ}

/-- A deletion order allowing ties between nonadjacent vertices. -/
def level : Vertex m → ℕ
  | .inl (.inr (.inr _)) => 0
  | .inr (_, .inr _, _) => 1
  | .inl (.inl (_,i)) => 2+3*i.val
  | .inr (_, .inl i, _) => 3+3*i.val
  | .inl (.inr (.inl i)) => 4+3*i.val

/-- Two slots suffice for all neighbors that are still present. -/
def later : Vertex m → Bool → Vertex m
  | .inl (.inr (.inr r)), c => .inr (r,.inr (),c)
  | .inr (r,.inr _,_), c => .inl (if c then right r (.inr ()) else left r (.inr ()))
  | .inl (.inl (r,i)), c =>
      if h : i.val < m then .inr (r,.inl ⟨i.val,h⟩,c) else .inl (row r i)
  | .inr (r,.inl i,_), c => .inl (if c then right r (.inl i) else shared i)
  | .inl (.inr (.inl i)), _ => .inl (shared i)

lemma later_point {p : Point m} {w : Witness m} (ha : belongs p w)
    (hl : level (.inl p) ≤ level (.inr w)) :
    ∃ c, later (.inl p) c = .inr w := by
  rcases w with ⟨r,(i|⟨⟩),b⟩ <;> rcases ha with rfl|rfl|rfl <;>
    simp only [left,right,row,shared,close,label,level,Fin.val_succ,Fin.coe_castSucc] at hl ⊢
  · exact ⟨b,by simp [later,i.isLt]⟩
  · omega
  · omega
  · omega
  · omega
  · exact ⟨b,rfl⟩

lemma later_witness {p : Point m} {w : Witness m} (ha : belongs p w)
    (hl : level (.inr w) ≤ level (.inl p)) :
    ∃ c, later (.inr w) c = .inl p := by
  rcases w with ⟨r,(i|⟨⟩),b⟩ <;> rcases ha with rfl|rfl|rfl <;>
    simp only [left,right,row,shared,close,label,level,Fin.val_succ,Fin.coe_castSucc] at hl ⊢
  · omega
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩
  · omega

lemma later_covers {v w : Vertex m} (ha : (H m).Adj v w) (hl : level v ≤ level w) :
    ∃ c, later v c = w := by
  rcases v with v|v <;> rcases w with w|w
  · exact False.elim ha
  · exact later_point ha hl
  · exact later_witness ha hl
  · exact False.elim ha

theorem degenerate (S : (H m).Subgraph) (hs : S.verts.Nonempty) :
    ∃ v ∈ S.verts, S.degree v ≤ 2 := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨v,hv,hmin⟩ := exists_min_image S.verts.toFinset level ⟨x,Set.mem_toFinset.mpr hx⟩
  refine ⟨v,Set.mem_toFinset.mp hv,?_⟩
  have hx : (S.neighborSet v).toFinset ⊆ univ.image (later v) := by
    intro w hw
    have hw' : w ∈ S.neighborSet v := by simpa only [Set.mem_toFinset] using hw
    obtain ⟨c,hc⟩ := later_covers (S.adj_sub hw')
      (hmin w (Set.mem_toFinset.mpr (S.edge_vert (S.symm hw'))))
    exact mem_image.mpr ⟨c,mem_univ _,hc⟩
  rw [← Subgraph.finset_card_neighborSet_eq_degree]
  exact (card_le_card hx).trans (card_image_le.trans (by decide))

end KWZ.Family
