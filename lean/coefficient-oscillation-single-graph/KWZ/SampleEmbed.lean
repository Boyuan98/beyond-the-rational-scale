import KWZ.Joint

/-!
# The two sampled rows give H₅₈ when their closing points differ
Only the last position of the first row uses its own extra slot.
-/
namespace KWZ.Extract
open SimpleGraph Fixed Uniform
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {G : SimpleGraph X} {ω η : RingData X} {ε : ℝ}

def side : Site → Bool × Spot
  | .point r => (r,.base)
  | .extra r => (r,.mark)
  | .proofAt r false => (r,.first)
  | .proofAt r true => (r,.second)

lemma side_injective : Function.Injective side := by
  change ∀ ⦃a b : Site⦄, side a = side b → a = b
  decide

def active (i : Ix) (s : Site) := side s = (false,.mark) → i = last

lemma active_encode (v : Vertex) : active (Fixed.encode v).1 (Fixed.encode v).2 := by
  rintro h
  rcases v with ((⟨r,i⟩|(i|r))|⟨r,b,c⟩)
  · simp [Fixed.encode,side] at h
  · simp [Fixed.encode,side] at h
  · rfl
  · cases c <;> simp [Fixed.encode,side] at h

omit [Fintype X] in
lemma embed_used {f : Ix → Site → X} (hg : Covers G f)
    (hi : ∀ i j s t, active i s → active j t → f i s = f j t → i = j ∧ s = t) :
    ¬ H.Free G := by
  let F := fun x : Vertex => f (Fixed.encode x).1 (Fixed.encode x).2
  have inj : Function.Injective F := by
    intro x y h
    obtain ⟨h₁,h₂⟩ := hi _ _ _ _ (active_encode x) (active_encode y) h
    exact encode_injective (Prod.ext h₁ h₂)
  have hp (p : Point) (w : Witness) (hw : belongs p w) : G.Adj (F (.inl p)) (F (.inr w)) := by
    obtain ⟨r,b,c⟩ := w
    have ha := hg b r c
    rcases hw with hp|hp|hp <;> subst p
    · cases b <;> exact ha.1
    · cases b <;> exact ha.2.1
    · cases b <;> exact ha.2.2
  intro hf
  apply hf
  refine ⟨⟨⟨F,?_⟩,inj⟩⟩
  rintro (p|w) (q|u) hh
  · exact False.elim hh
  · exact hp _ _ hh
  · exact (hp _ _ hh).symm
  · exact False.elim hh

def locate (G : SimpleGraph X) (ω η : RingData X) (i : Ix) : Bool × Spot → X
  | (false,s) => atSpot G ω i s
  | (true,s) => atSpot G η i s

def layout (G : SimpleGraph X) (ω η : RingData X) (i : Ix) (s : Site) :=
  locate G ω η i (side s)

lemma last_separate (h : CleanPair G ω η) (hs : stream G ω = stream G η)
    (hne : labelAt G ω last ≠ labelAt G η last) {i j : Ix} {s t : Spot}
    (hi : (false,s) = (false,Spot.mark) → i = last)
    (he : atSpot G ω i s = atSpot G η j t) : False := by
  obtain ⟨h₁,h₂⟩ := h.only_labels he
  subst s t
  have hi' := hi rfl
  subst i
  cases j using Fin.lastCases with
  | last => exact hne he
  | cast j =>
    have hx : atSpot G ω j.castSucc .mark = atSpot G η j.castSucc .mark := congrFun hs j
    have hu := h.1.unique (he.trans hx.symm)
    exact Fin.castSucc_ne_last j hu.1.symm

lemma place_unique (h : CleanPair G ω η) (hs : stream G ω = stream G η)
    (hne : labelAt G ω last ≠ labelAt G η last) {i j : Ix} {s t : Bool × Spot}
    (hi : s = (false,.mark) → i = last) (hj : t = (false,.mark) → j = last)
    (he : locate G ω η i s = locate G ω η j t) : i = j ∧ s = t := by
  rcases s with ⟨r,s⟩
  rcases t with ⟨r',t⟩
  cases r <;> cases r'
  · obtain ⟨ha,hb⟩ := h.1.unique (i := i) (j := j) (s := s) (t := t) he
    exact ⟨ha,congrArg (Prod.mk false) hb⟩
  · exact (last_separate h hs hne (j := j) (t := t) hi he).elim
  · exact (last_separate h hs hne (j := i) (t := s) hj he.symm).elim
  · obtain ⟨ha,hb⟩ := h.2.1.unique (i := i) (j := j) (s := s) (t := t) he
    exact ⟨ha,congrArg (Prod.mk true) hb⟩

lemma layout_edges (h : CleanPair G ω η) (hs : stream G ω = stream G η) :
    Covers G (layout G ω η) := by
  intro b r c
  cases b with
  | inl i =>
    have hx := h.1.1.step i
    have hy := h.2.1.1.step i
    have he : labelAt G η i.castSucc = labelAt G ω i.castSucc := congrFun hs.symm i
    cases r
    · have hz : Stability.common G (labelAt G η i.castSucc) (pairAt G ω i.castSucc) :=
        he.symm ▸ hx.third
      cases c
      · exact ⟨hx.relation.2.2.1.1,hx.relation.2.2.2.1,hz.1⟩
      · exact ⟨hx.relation.2.2.1.2,hx.relation.2.2.2.2,hz.2⟩
    · cases c
      · exact ⟨hy.relation.2.2.1.1,hy.relation.2.2.2.1,hy.third.1⟩
      · exact ⟨hy.relation.2.2.1.2,hy.relation.2.2.2.2,hy.third.2⟩
  | inr _ =>
    have hx := h.1.1.final
    have hy := h.2.1.1.final
    cases r <;> cases c
    · exact ⟨hx.relation.2.2.1.1,hx.relation.2.2.2.1,hx.third.1⟩
    · exact ⟨hx.relation.2.2.1.2,hx.relation.2.2.2.2,hx.third.2⟩
    · exact ⟨hy.relation.2.2.1.1,hy.relation.2.2.2.1,hy.third.1⟩
    · exact ⟨hy.relation.2.2.1.2,hy.relation.2.2.2.2,hy.third.2⟩

lemma sampled_agree (hg : H.Free G) (a : Joint X)
    (h : CleanPair G (fromLeft G a) (fromRight G a)) : Agree G a := by
  refine ⟨h.1.1,h.2.1.1,?_⟩
  have hh : stream G (fromLeft G a) = stream G (fromRight G a) := by
    funext i
    exact (h.1.1.inputs i).trans (h.2.1.1.inputs i).symm
  by_contra hn
  apply embed_used (layout_edges h hh) _ hg
  intro i j s t hi hj he
  obtain ⟨h₁,h₂⟩ := place_unique h hh hn (i := i) (j := j) (s := side s) (t := side t)
    hi hj he
  exact ⟨h₁,side_injective h₂⟩

theorem Near.disagree [Nonempty X] (h : Near G ε) :
    rate (fun a => ¬Agree G a) ≤ 315520*ε :=
  (rate_le (fun a => mt (sampled_agree h.free a))).trans h.dirty_pair

end
end KWZ.Extract
