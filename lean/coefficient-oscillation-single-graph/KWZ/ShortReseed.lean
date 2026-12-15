import KWZ.ShortLayout

/-! # Resampling the closing slot and eliminating ambiguity -/
namespace KWZ.Short
open SimpleGraph Extract Finset Uniform Codegree
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {G : SimpleGraph X} {ω : RingData X} {ε : ℝ}

abbrev Pool (X : Type) := RingData X × Seed X

def repack (G : SimpleGraph X) : Pool X ≃ Joint X :=
  ((encode G 0).prodCongr (Equiv.refl (Seed X))).trans
    (Equiv.prodAssoc (Word X) (Seed X) (Seed X))

lemma repack_left (G : SimpleGraph X) (d : Pool X) :
    fromLeft G (repack G d) = d.1 := (encode G 0).symm_apply_apply d.1

lemma repack_right (G : SimpleGraph X) (d : Pool X) (h : Success G d.1) :
    fromRight G (repack G d) = run G (stream G d.1,d.2) := by
  change run G ((encode G 0 d.1).1,d.2) = _
  rw [h.encode_eq]
  rfl

def replace (k : Key) (d : Pool X) : Pool X :=
  ((d.1.1,Function.update d.1.2 last k),d.2)

def resample (X : Type) : Key × Pool X ≃ Key × Pool X where
  toFun t := (t.2.1.2 last,replace t.1 t.2)
  invFun t := (t.2.1.2 last,replace t.1 t.2)
  left_inv t := by simp [replace]
  right_inv t := by simp [replace]

lemma all_keys (p : Pool X → Prop) :
    rate (fun d => ∃ k, p (replace k d)) ≤ 6 * rate p := by
  have hx := rate_equiv (resample X) (fun t => p t.2)
  rw [rate_snd,rate_prod] at hx
  have hs : size Key = 6 := by simp [Key,size]
  unfold avg at hx
  rw [hs,div_eq_iff (by norm_num : (6:ℝ) ≠ 0),mul_comm (rate p)] at hx
  apply (rate_any (fun k d => p (replace k d))).trans
  exact hx.le

lemma same_stream (G : SimpleGraph X) (d : Pool X) (k : Key) :
    stream G (replace k d).1 = stream G d.1 := by
  funext i
  simp only [stream,labelAt,dec,replace,Function.update_of_ne (Fin.castSucc_ne_last i)]

lemma rank_inj {x y : X} {q q' : X × X} (hp : basic G (x,y))
    (hq : joined G (x,y) q) (hq' : joined G (x,y) q')
    (he : rank G x y q = rank G x y q') : q = q' := by
  rw [rank_eq hp hq,rank_eq hp hq'] at he
  exact congrArg Subtype.val ((slots hp).injective he)

lemma one_key (G : SimpleGraph X) (d : Pool X) (k : Key)
    (h : Agree G (repack G (replace k d))) :
    ∃ q, Entry G (d.1.1 last) (d.1.1 0) (labelAt G (run G (stream G d.1,d.2)) last) q ∧
      rank G (d.1.1 last) (d.1.1 0) q = k := by
  obtain ⟨hl,_,he⟩ := h
  rw [repack_left] at hl he
  rw [repack_right G _ hl,same_stream] at he
  change labelAt G (replace k d).1 last = labelAt G (run G (stream G d.1,d.2)) last at he
  rw [← he]
  refine ⟨pairAt G (replace k d).1 last,hl.final,?_⟩
  have hk : rank G ((replace k d).1.1 last) ((replace k d).1.1 (rot last))
      (pairAt G (replace k d).1 last) = (replace k d).1.2 last := (hl last).2
  rw [rot_last] at hk
  simpa only [replace,Function.update_self] using hk

lemma consistent (G : SimpleGraph X) (d : Pool X)
    (h : ∀ k, Agree G (repack G (replace k d))) :
    covered G (d.1.1 last,d.1.1 0) := by
  obtain ⟨q₀,h₀,_⟩ := one_key G d 0 (h 0)
  refine ⟨labelAt G (run G (stream G d.1,d.2)) last,h₀.first,?_⟩
  intro q hq
  let k := rank G (d.1.1 last) (d.1.1 0) q
  obtain ⟨q',he,hr⟩ := one_key G d k (h k)
  have hx : q' = q := rank_inj h₀.first he.relation hq hr
  subst q'
  exact he

theorem Ready.holes [Nonempty X] (h : Ready G ε) :
    rate (fun p => ¬covered G p) ≤ 26886*ε := by
  let f := fun ω : RingData X => ¬covered G (ω.1 last, ω.1 0)
  have hf : rate f = rate (fun p => ¬covered G p) := by
    have hx := ring_pair (fun p => ¬covered G p) last
    rw [rot_last] at hx
    exact hx
  rw [← hf,← rate_fst (Y := Seed X) f]
  apply le_trans _ ((all_keys (fun d : Pool X => ¬Agree G (repack G d))).trans _)
  · apply rate_le
    intro d hd
    by_contra! he
    exact hd (consistent G d he)
  · rw [rate_equiv (repack G) (fun a => ¬Agree G a)]
    linarith only [h.disagree]

end
end KWZ.Short
