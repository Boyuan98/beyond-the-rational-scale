import KWZ.ShortRead

/-! # The finite two-row experiment -/
namespace KWZ.Short
open SimpleGraph Extract Finset Uniform
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {G : SimpleGraph X} {ω : RingData X} {ε : ℝ}

lemma card_eq (X : Type) [Fintype X] : Fintype.card (RingData X) = Fintype.card (Source X) := by
  simp only [RingData,Source,Seed,Word,Ix,Step,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [show 4 = 3+1 from rfl,pow_succ,mul_assoc]

def encode (G : SimpleGraph X) (j : Ix) : RingData X ≃ Source X :=
  Classical.choose (complete (card_eq X) (read_inj G j))

lemma Success.encode_eq (h : Success G ω) (j : Ix) : encode G j ω = readFrom G j ω :=
  Classical.choose_spec (complete (card_eq X) (read_inj G j)) _ h

def run (G : SimpleGraph X) (s : Source X) := (encode G 0).symm s

lemma run_rate (G : SimpleGraph X) (p : RingData X → Prop) :
    rate (fun s => p (run G s)) = rate p := rate_equiv (encode G 0).symm p

lemma Success.read_eq {s : Source X} (h : Success G (run G s)) :
    readFrom G 0 (run G s) = s := by
  rw [← h.encode_eq]
  exact (encode G 0).apply_symm_apply s

lemma Success.from_start {s : Source X} (h : Success G (run G s)) :
    (run G s).1 0 = s.2.1 := congrArg (fun z => z.2.1) h.read_eq

lemma Success.inputs {s : Source X} (h : Success G (run G s)) (i : Step) :
    labelAt G (run G s) i.castSucc = s.1 i :=
  congrFun (congrArg Prod.fst h.read_eq) i

lemma wire_inj (G : SimpleGraph X) (j : Ix) (word : Word X) (s t : Seed X)
    (hs : Success G (run G (word,s))) (ht : Success G (run G (word,t)))
    (he : (readFrom G j (run G (word,s))).2 = (readFrom G j (run G (word,t))).2) :
    s = t := by
  have hx : (readFrom G j (run G (word,s))).1 = (readFrom G j (run G (word,t))).1 := by
    funext i
    exact (hs.inputs i).trans (ht.inputs i).symm
  have hu := read_inj G j _ _ hs ht (Prod.ext hx he)
  exact congrArg Prod.snd ((encode G 0).symm.injective hu)

lemma fixed_position (G : SimpleGraph X) (j : Ix) (w : Word X) (p : X → Prop) :
    rate (fun s : Seed X => Success G (run G (w,s)) ∧ p ((run G (w,s)).1 j)) ≤ rate p := by
  rw [← rate_fst (Y := Keys) p]
  exact rate_inj rfl (fun s => (readFrom G j (run G (w,s))).2)
    (fun s t hs ht => wire_inj G j w s t hs.1 ht.1) (fun s hs => hs.2)

def fromLeft (G : SimpleGraph X) (a : Joint X) := run G (a.1,a.2.1)
def fromRight (G : SimpleGraph X) (a : Joint X) := run G (a.1,a.2.2)

def swap (X : Type) : Joint X ≃ Joint X :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)

lemma swap_left (G : SimpleGraph X) (a : Joint X) :
    fromLeft G (swap X a) = fromRight G a := rfl

lemma swap_right (G : SimpleGraph X) (a : Joint X) :
    fromRight G (swap X a) = fromLeft G a := rfl

lemma left_rate [Nonempty X] (G : SimpleGraph X) (p : RingData X → Prop) :
    rate (fun a => p (fromLeft G a)) = rate p := by
  rw [← rate_equiv (Equiv.prodAssoc (Word X) (Seed X) (Seed X))]
  exact (rate_fst (Y := Seed X) (fun s => p (run G s))).trans (run_rate G p)

lemma right_rate [Nonempty X] (G : SimpleGraph X) (p : RingData X → Prop) :
    rate (fun a => p (fromRight G a)) = rate p := by
  rw [← rate_equiv (swap X)]
  exact left_rate G p

lemma ring_pair [Nonempty X] (p : X × X → Prop) (i : Ix) :
    rate (fun ω : RingData X => p (ω.1 i,ω.1 (rot i))) = rate p :=
  (rate_fst (Y := Keys) (fun v : Ix → X => p (v i,v (rot i)))).trans (coord₂ (ne_rot i) p)

lemma ring_any [Nonempty X] (p : X × X → Prop) :
    rate (fun ω : RingData X => ∃ i, p (ω.1 i,ω.1 (rot i))) ≤ 4 * rate p := by
  have ht := rate_union (p := fun i (ω : RingData X) => p (ω.1 i,ω.1 (rot i)))
    (fun i => (ring_pair p i).le)
  simpa only [Ix,size_fin,Nat.cast_ofNat] using ht

theorem Near.fail [Nonempty X] (h : Near G ε) :
    rate (fun ω => ¬Success G ω) ≤ 1600*ε := by
  have hm : rate (fun ω => ¬Success G ω) ≤ 4 * rate (fun p => ¬eligible G p) := by
    apply le_trans _ (ring_any (fun p => ¬eligible G p))
    apply rate_le
    intro ω hn
    by_contra! he
    exact hn (fun i => (he i).decode (ω.2 i))
  linarith only [hm,h.eligible_bad]

end
end KWZ.Short
