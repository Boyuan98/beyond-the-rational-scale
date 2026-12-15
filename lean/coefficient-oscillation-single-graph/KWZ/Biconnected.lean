import KWZ.ConnectRow

/-! # The two rows stay joined after at most one deletion -/
namespace KWZ.Family
open SimpleGraph
variable {m : ℕ} {s : Set (Vertex m)} {z : ↥(sᶜ)} {i : Fin m}

lemma all_shared (hs : s.Subsingleton) (hi : pt (shared i) ∈ sᶜ)
    (hz : Hit z (pt (shared i))) (j : Fin m) : Hit z (pt (shared j)) := by
  obtain ⟨r,hr⟩ := intact_exists hs
  exact (entire_row hs hr hi hz j.castSucc).block hs (hr _) r (.inl j)
    (Or.inl rfl) (Or.inr (.inr rfl))

lemma all_rows [NeZero m] (hs : s.Subsingleton) (hi : pt (shared i) ∈ sᶜ)
    (hz : Hit z (pt (shared i))) (r : Bool) (j : Fin (m+1)) : Hit z (pt (row r j)) := by
  by_cases hr : Intact s r
  · exact entire_row hs hr hi hz j
  unfold Intact at hr
  push Not at hr
  obtain ⟨u,hu⟩ := hr
  have hv (k : Fin m) : pt (shared k) ∈ sᶜ :=
    (survive hs (show pt (row r u) ≠ pt (shared k) by simp [pt,row,shared])).resolve_left hu
  by_cases hj : j.val < m
  · let k : Fin m := ⟨j.val,hj⟩
    exact (all_shared hs hi hz k).block hs (hv k) r (.inl k)
      (Or.inr (.inr rfl)) (Or.inl rfl)
  · let k : Fin m := ⟨m-1,by have hp := NeZero.ne m; omega⟩
    have he : j = k.succ := Fin.ext (by have hp := NeZero.ne m; simp [k];omega)
    rw [he]
    exact (all_shared hs hi hz k).block hs (hv k) r (.inl k)
      (Or.inr (.inr rfl)) (Or.inr (.inl rfl))

lemma all_vertices [NeZero m] (hs : s.Subsingleton) (hi : pt (shared i) ∈ sᶜ)
    (hz : Hit z (pt (shared i))) (v : Vertex m) : Hit z v := by
  have ht := all_rows hs hi hz
  have hl (r : Bool) (b : Block m) : Hit z (pt (left r b)) := by
    cases b <;> exact ht r _
  have hr (r : Bool) (b : Block m) : Hit z (pt (right r b)) := by
    cases b <;> exact ht r _
  have hv (r : Bool) (b : Block m) : pt (left r b) ∈ sᶜ ∨ pt (right r b) ∈ sᶜ :=
    survive hs (fun he => (block_ne r b).1 (Sum.inl.inj he))
  rcases v with ((⟨r,j⟩ | (j | r)) | ⟨r,b,c⟩)
  · exact ht r j
  · exact all_shared hs hi hz j
  · let b : Block m := .inr ()
    rcases hv r b with h|h
    · exact (hl r b).block hs h r b (Or.inl rfl) (Or.inr (.inr rfl))
    · exact (hr r b).block hs h r b (Or.inr (.inl rfl)) (Or.inr (.inr rfl))
  · rcases hv r b with h|h
    · exact (hl r b).step h (Or.inl rfl)
    · exact (hr r b).step h (Or.inr (.inl rfl))

theorem connected_after (hm : 2 ≤ m) (s : Set (Vertex m)) (h : s.ncard ≤ 1) :
    ((H m).induce sᶜ).Connected := by
  haveI : NeZero m := ⟨by omega⟩
  have hs := Set.ncard_le_one_iff_subsingleton.mp h
  let j : Fin m := ⟨1,hm⟩
  have he : pt (shared (0 : Fin m)) ≠ pt (shared j) := by
    simp [pt,shared,Fin.ext_iff,j]
  have hbase : ∃ i : Fin m, pt (shared i) ∈ sᶜ := by
    rcases survive hs he with hi|hi
    · exact ⟨0,hi⟩
    · exact ⟨j,hi⟩
  obtain ⟨i,hi⟩ := hbase
  let z : ↥(sᶜ) := ⟨pt (shared i),hi⟩
  have hz : Hit z (pt (shared i)) := fun _ => Reachable.rfl
  rw [connected_iff_exists_forall_reachable]
  exact ⟨z,fun w => all_vertices hs hi hz w.val w.property⟩

end KWZ.Family
