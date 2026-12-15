import KWZ.Hits

/-! # Comparing two rows conditioned on their common input word -/
namespace KWZ.Extract
open SimpleGraph Finset Uniform Codegree
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {G : SimpleGraph X} {ω η : RingData X} {ε : ℝ}

def cross (G : SimpleGraph X) (ω η : RingData X) :=
  ∃ i j s, Success G η ∧ nonlabel G η j (atSpot G ω i s)

def Clean (G : SimpleGraph X) (ω : RingData X) := Success G ω ∧ ¬clash G ω

def CleanPair (G : SimpleGraph X) (ω η : RingData X) :=
  Clean G ω ∧ Clean G η ∧ ¬cross G ω η ∧ ¬cross G η ω

def Agree (G : SimpleGraph X) (a : Joint X) :=
  Success G (fromLeft G a) ∧ Success G (fromRight G a) ∧
    labelAt G (fromLeft G a) last = labelAt G (fromRight G a) last

lemma Clean.unique (h : Clean G ω) {i j : Ix} {s t : Spot}
    (he : atSpot G ω i s = atSpot G ω j t) : i = j ∧ s = t := by
  by_cases hij : i = j
  · subst j
    exact ⟨rfl,h.1.distinct i he⟩
  · have hc : clash G ω := ⟨i,j,s,hij,h.1,he.symm ▸ atSpot_mem G ω j t⟩
    exact False.elim (h.2 hc)

lemma CleanPair.flip (h : CleanPair G ω η) : CleanPair G η ω :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

lemma CleanPair.only_labels (h : CleanPair G ω η) {i j : Ix} {s t : Spot}
    (he : atSpot G ω i s = atSpot G η j t) : s = .mark ∧ t = .mark := by
  constructor
  · by_contra hs
    exact h.2.2.2 ⟨j,i,t,h.1.1,he ▸ nonlabel_spot G ω i s hs⟩
  · by_contra ht
    exact h.2.2.1 ⟨i,j,s,h.2.1.1,he.symm ▸ nonlabel_spot G η j t ht⟩

variable [Nonempty X]

lemma Near.cross_single (h : Near G ε) (ω : RingData X) (w : Word X)
    (i j : Ix) (s : Spot) :
    rate (fun y : Seed X => Success G (run G (w,y)) ∧
      nonlabel G (run G (w,y)) j (atSpot G ω i s)) ≤ 2*ε := by
  let a := atSpot G ω i s
  have ht := fixed_position G j w (fun z => a=z ∨ G.Adj a z)
  apply le_trans _ (le_trans ht ((rate_or _ _).trans _))
  · apply rate_le
    rintro y ⟨hs,he⟩
    refine ⟨hs,?_⟩
    have hc := (hs.entry j).relation.2.2.1
    rcases he with he|he|he
    · exact Or.inl he
    · exact Or.inr ((show a = _ from he).symm ▸ hc.1.symm)
    · exact Or.inr ((show a = _ from he).symm ▸ hc.2.symm)
  · linarith only [h.fixed a,h.adj a]

lemma Near.cross_given (h : Near G ε) (ω : RingData X) (w : Word X) :
    rate (fun y => cross G ω (run G (w,y))) ≤ 26912*ε := by
  have hu := rate_union fun i => rate_union fun j =>
    rate_union (fun s => h.cross_single ω w i j s)
  have h₁ : size Spot = 4 := by
    rw [size,show Fintype.card Spot = 4 by decide]
    norm_num
  have h₂ : size Ix = 58 := by simp [Ix,size]
  exact hu.trans_eq (by rw [h₁,h₂]; ring)

lemma Near.cross_both (h : Near G ε) :
    rate (fun a => cross G (fromLeft G a) (fromRight G a)) ≤ 26912*ε ∧
    rate (fun a => cross G (fromRight G a) (fromLeft G a)) ≤ 26912*ε := by
  have hx : rate (fun a => cross G (fromLeft G a) (fromRight G a)) ≤ 26912*ε := by
    apply rate_cond
    intro word
    apply rate_cond
    intro seed
    exact h.cross_given (run G (word,seed)) word
  refine ⟨hx,?_⟩
  rw [← rate_equiv (swap X)]
  exact hx

lemma Near.dirty (h : Near G ε) : rate (fun ω => ¬Clean G ω) ≤ 130848*ε := by
  have hh := h.fail
  have ht := h.clash
  exact (rate_cover (q := fun ω => ¬Success G ω) (s := Extract.clash G) (by unfold Clean;tauto)).trans
    (by linarith only [hh,ht])

theorem Near.dirty_pair (h : Near G ε) :
    rate (fun a => ¬ CleanPair G (fromLeft G a) (fromRight G a)) ≤ 315520*ε := by
  let p := fun a => ¬Clean G (fromLeft G a)
  let q := fun a => ¬Clean G (fromRight G a)
  let r := fun a => cross G (fromLeft G a) (fromRight G a)
  let s := fun a => cross G (fromRight G a) (fromLeft G a)
  have hp : rate p ≤ 130848*ε := (left_rate G (fun ω => ¬Clean G ω)).le.trans h.dirty
  have hq : rate q ≤ 130848*ε := (right_rate G (fun ω => ¬Clean G ω)).le.trans h.dirty
  have hr : rate r ≤ 26912*ε := h.cross_both.1
  have hs : rate s ≤ 26912*ε := h.cross_both.2
  apply le_trans _ ((rate_or (fun a => p a ∨ q a) (fun a => r a ∨ s a)).trans _)
  · apply rate_le
    unfold CleanPair p q r s
    tauto
  · linarith only [hp,hq,hr,hs,rate_or p q,rate_or r s]

end
end KWZ.Extract
