import KWZ.ShortJoint
import KWZ.FamilySlots

/-!
# Clean four-step rows with different closing labels
Only the probability of this event is needed for the short-row proof.
-/
namespace KWZ.Short
open SimpleGraph Uniform
open KWZ.Fixed (Site)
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
    Family.Covers G (layout G ω η) := by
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


def spoiled (G : SimpleGraph X) (a : Joint X) :=
  CleanPair G (fromLeft G a) (fromRight G a) ∧
  labelAt G (fromLeft G a) last ≠ labelAt G (fromRight G a) last

def picture (G : SimpleGraph X) (a : Joint X) := layout G (fromLeft G a) (fromRight G a)

variable {a : Joint X}

lemma spoiled.word (h : spoiled G a) : stream G (fromLeft G a) = stream G (fromRight G a) := by
  funext i
  exact (h.1.1.1.inputs i).trans (h.1.2.1.1.inputs i).symm

lemma spoiled.covers (h : spoiled G a) : Family.Covers G (picture G a) :=
  layout_edges h.1 h.word

lemma spoiled.unique (h : spoiled G a) {i j : Ix} {s t : Site}
    (hi : Family.Active i s) (hj : Family.Active j t)
    (he : picture G a i s = picture G a j t) : i = j ∧ s = t := by
  have hs : side s = (false,Spot.mark) → i = last := fun heq =>
    hi (side_injective (show _ = side (.extra false) from heq))
  have ht : side t = (false,Spot.mark) → j = last := fun heq =>
    hj (side_injective (show _ = side (.extra false) from heq))
  obtain ⟨hx,hy⟩ := place_unique h.1 h.word h.2 hs ht he
  exact ⟨hx,side_injective hy⟩

structure Ready (G : SimpleGraph X) (ε : ℝ) : Prop extends Near G ε where
  rare : rate (spoiled G) ≤ ε

theorem Ready.disagree [Nonempty X] (h : Ready G ε) :
    rate (fun a => ¬Agree G a) ≤ 4481*ε := by
  apply le_trans _ ((rate_or (fun a => ¬ CleanPair G (fromLeft G a) (fromRight G a))
    (spoiled G)).trans _)
  · apply rate_le
    intro a hn
    by_cases hc : CleanPair G (fromLeft G a) (fromRight G a)
    · exact Or.inr ⟨hc,fun he => hn ⟨hc.1.1,hc.2.1.1,he⟩⟩
    · exact Or.inl hc
  · linarith only [h.toNear.dirty_pair,h.rare]

end
end KWZ.Short
