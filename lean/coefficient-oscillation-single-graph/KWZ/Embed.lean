import KWZ.Shape

/-! # A clean closed walk of length 58 yields an ordinary copy -/
namespace KWZ.Transition
open SimpleGraph Finset Fixed KWZ.Walk
open scoped Classical
noncomputable section
variable {X : Type*} {G : SimpleGraph X} {w : Weight X}

lemma card_six (a b c d e f : X) :
    #({a,b,c,d,e,f} : Finset X) ≤ 6 := by
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  simp

lemma no_overlap (a d : X × X) (e : Payload X) (hn : (joined a d e).Nodup) :
    Disjoint (resident a) (resident d) ∧ Disjoint (resident a) (colors e) := by
  simp only [joined,headList,tailList,List.cons_append,List.nil_append,List.nodup_cons,
    List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at hn
  simp only [resident,colors,Finset.disjoint_left,Finset.mem_insert,Finset.mem_singleton]
  grind

lemma Sound.admissible (h : Sound G w) : Admissible (paired w) resident colors 6 := by
  refine ⟨pair_nn h,pair_symm h,?_,?_,?_,?_⟩
  · intro x
    have h' := card_insert_le x.1 ({x.2} : Finset X)
    rw [card_singleton] at h'
    unfold resident
    exact (Nat.cast_le.mpr h').trans (by norm_num)
  · intro e
    unfold colors
    exact (Nat.cast_le.mpr (card_six _ _ _ _ _ _)).trans (by norm_num)
  · intro a d e hp
    exact (no_overlap _ _ _ (h.shape hp).1).1
  · intro a d e hp
    exact (no_overlap _ _ _ (h.shape hp).1).2

theorem embed (h : Sound G w) (hc : Cycle (paired w) resident colors 58) : ¬ H.Free G := by
  obtain ⟨f,hsep,hlink,hweight⟩ := hc
  let z := fun i => atSite (f i).1 (f i).2.2
  have hi (i j : Fin 58) (s t : Site) (he : z i s = z j t) : i = j ∧ s = t := by
    have hx := atSite_mem (f i).1 (f i).2.1 (f i).2.2 s
    have hy := atSite_mem (f j).1 (f j).2.1 (f j).2.2 t
    have hij := hsep i j (z i s) hx (he.symm ▸ hy)
    subst j
    refine ⟨rfl,?_⟩
    unfold z at he
    rw [atSite_get _ (f i).2.1, atSite_get _ (f i).2.1] at he
    exact ord_inj ((List.nodup_iff_injective_get.mp (h.shape (hweight i)).1) he)
  apply embed_slots _ hi
  intro b r c
  have he := hlink (index b) (next b) (index_link b)
  obtain ⟨_,hx,hy⟩ := h.shape (hweight (index b))
  have hu := hx.2 c
  have hv := hy.2 c
  unfold z
  rw [← he]
  cases r with
  | false =>
    refine ⟨hu.1,hu.2.1,?_⟩
    cases b with
    | inl i => exact hu.2.2.1
    | inr u => exact hu.2.2.2
  | true =>
    refine ⟨hv.1,hv.2.1,?_⟩
    cases b <;> exact hv.2.2.1

end
end KWZ.Transition
