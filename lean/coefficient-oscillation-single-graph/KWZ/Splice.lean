import KWZ.SpliceSites

/-! # Splicing a long path and the three remaining steps of a short row -/
namespace KWZ.Short
open SimpleGraph Finset Uniform Transition
open KWZ.Fixed (Site)
open KWZ.Family (Active)
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {G : SimpleGraph X} {c : X → Bool}
  {p : ℕ} {v : Fin (p+1) → X × X} {e : Fin p → Joint X} {a : Joint X}

abbrev Wide (p : ℕ) := Fin (p+2+1)

def back (i : Wide p) (h : ¬ i.val < p) : Ix := ⟨i.val-p+1,by omega⟩

lemma back_ne (i : Wide p) (h : ¬ i.val < p) : back i h ≠ 0 := by
  simp [back,Fin.ext_iff]

lemma back_active {i : Wide p} {s : Site} (h : ¬ i.val < p) (hs : Active i s) :
    Active (back i h) s := by
  intro he
  have hh := hs he
  apply Fin.ext
  simp only [back,Fin.val_last,hh]
  omega

lemma front_active {i : Wide p} {s : Site} (h : i.val < p) (hs : Active i s) :
    s ≠ .extra false := by
  intro he
  rw [hs he,Fin.val_last] at h
  omega

def glue (G : SimpleGraph X) (a : Joint X) (v : Fin (p+1) → X × X) (e : Fin p → Joint X)
    (i : Wide p) :=
  if h : i.val < p then node G v e ⟨i.val,h⟩ else picture G a (back i h)

lemma Replace.glue_unique (h : Replace G c a v e) (i j : Wide p) (s t : Site)
    (hs : Active i s) (ht : Active j t)
    (he : glue G a v e i s = glue G a v e j t) : i = j ∧ s = t := by
  unfold glue at he
  split_ifs at he with hi hj hj
  · obtain ⟨hu,ht'⟩ := h.toTrail.node_unique (front_active hi hs) (front_active hj ht) he
    exact ⟨Fin.ext (congrArg (@Fin.val p) hu),ht'⟩
  · exact (h.no_cross (front_active hi hs) (back_ne _ hj) (back_active hj ht) he).elim
  · exact (h.no_cross (front_active hj ht) (back_ne _ hi) (back_active hi hs) he.symm).elim
  · obtain ⟨hu,ht'⟩ := h.retained.1.unique (back_active hi hs) (back_active hj ht) he
    refine ⟨Fin.ext ?_,ht'⟩
    simp only [Fin.ext_iff,back] at hu
    omega

lemma Replace.glue_first (h : Replace G c a v e) (hp : 0 < p) (r : Bool) :
    glue G a v e 0 (.point r) = picture G a 0 (.point r) := by
  rw [glue,dif_pos (show (0 : Wide p).val < p from hp),node]
  exact (congrArg (fun w => pick w r) h.start).trans (pick_picture _ _ _ _)

lemma glue_last (G : SimpleGraph X) (a : Joint X) (v : Fin (p+1) → X × X) (e : Fin p → Joint X) :
    glue G a v e (Fin.last (p+2)) = picture G a (Fin.last 3) := by
  have hl : ¬ (Fin.last (p+2)).val < p := by simp
  rw [glue,dif_neg hl]
  congr 1
  apply Fin.ext
  simp [back]

lemma Replace.glue_next (h : Replace G c a v e) (i : Fin (p+2)) (hi : i.val < p) (r : Bool) :
    glue G a v e i.succ (.point r) = pick (v (Fin.succ (⟨i.val,hi⟩ : Fin p))) r := by
  rw [glue]
  split_ifs with hj
  · rfl
  · simp only [Fin.val_succ] at hj
    have hu : back i.succ hj = 1 := Fin.ext (by simp only [back, Fin.val_succ];omega)
    have hv : Fin.succ (⟨i.val,hi⟩ : Fin p) = Fin.last p := Fin.ext (by simp;omega)
    rw [hu,hv,h.finish,pick_picture]

lemma Replace.glue_covers (h : Replace G c a v e) (hp : 0 < p) :
    Family.Covers G (glue G a v e) := by
  intro b r d
  cases b with
  | inl i =>
    simp only [Family.index,Family.next,Family.pivot]
    by_cases hi : i.val < p
    · rw [h.glue_next i hi,glue,dif_pos (show i.castSucc.val < p from hi)]
      exact (h.link ⟨_,hi⟩).step r d
    · let t : Fin 3 := ⟨i.val-p+1,by omega⟩
      have hj : ¬ i.castSucc.val < p := hi
      have hk : ¬ i.succ.val < p := by simp;omega
      have hu : back i.castSucc hj = t.castSucc := rfl
      have hw : back i.succ hk = t.succ := Fin.ext (by simp only [back,t,Fin.val_succ];omega)
      rw [glue,dif_neg hj,glue,dif_neg hk,hu,hw]
      exact h.retained.1.covers (.inl t) r d
  | inr b =>
    simp only [Family.index,Family.next,Family.pivot]
    rw [glue_last,h.glue_first hp]
    exact h.retained.1.covers (.inr b) r d

theorem Replace.embeds (h : Replace G c a v e) (hp : 0 < p) : ¬ (Family.H (p+2)).Free G :=
  Family.embed_slots (h.glue_covers hp) h.glue_unique

end
end KWZ.Short
