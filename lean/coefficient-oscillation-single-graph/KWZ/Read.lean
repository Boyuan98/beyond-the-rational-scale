import KWZ.Equidist

/-!
# Reading a successful cycle from any initial position
At each step, the witness slot is recomputed using the input pair of
the chosen orientation. Agreement of slots on different pairs is never
assumed.
-/
namespace KWZ.Extract
open SimpleGraph Finset Uniform
open scoped Classical
noncomputable section

abbrev Ix := Fin 58
abbrev Step := Fin 57
abbrev last : Ix := Fin.last 57
abbrev Keys := Ix → Key
abbrev RingData (X : Type) := (Ix → X) × Keys
abbrev Seed (X : Type) := X × Keys
abbrev Word (X : Type) := Step → X
abbrev Source (X : Type) := Word X × Seed X
abbrev Joint (X : Type) := Word X × Seed X × Seed X

def rot (i : Ix) : Ix := if h : i.val+1 < 58 then ⟨i.val+1,h⟩ else 0

lemma rot_cast (i : Step) : rot i.castSucc = i.succ := by
  have h : i.castSucc.val + 1 < 58 := by change i.val+1 < 58; omega
  rw [rot,dif_pos h]
  rfl

lemma rot_last : rot last = 0 := by decide

lemma ne_rot (i : Ix) : i ≠ rot i := by
  unfold rot
  split <;> rw [Ne,Fin.ext_iff] <;> simp only [Fin.val_zero] <;> omega

lemma two_rot (i : Ix) : rot (rot i) ≠ i := by
  unfold rot
  split <;> split <;> rw [Ne,Fin.ext_iff] <;> simp_all only [Fin.val_zero] <;> omega

lemma outside {i j : Ix} (h : i ≠ j) :
    (j ≠ i ∧ j ≠ rot i) ∨ (rot j ≠ i ∧ rot j ≠ rot i) := by
  by_cases hj : j = rot i
  · subst j
    exact Or.inr ⟨two_rot i,(ne_rot _).symm⟩
  · exact Or.inl ⟨h.symm,hj⟩

variable {X : Type} [Fintype X] {G : SimpleGraph X} {ω η : RingData X}

def dec (G : SimpleGraph X) (ω : RingData X) (i : Ix) :=
  decode G (ω.1 i) (ω.1 (rot i)) (ω.2 i)

def labelAt (G : SimpleGraph X) (ω : RingData X) (i : Ix) := (dec G ω i).1
def pairAt (G : SimpleGraph X) (ω : RingData X) (i : Ix) := (dec G ω i).2

def Success (G : SimpleGraph X) (ω : RingData X) :=
  ∀ i, Outputs G (ω.1 i) (ω.1 (rot i)) (ω.2 i) (dec G ω i)

lemma Success.entry (h : Success G ω) (i : Ix) :
    Entry G (ω.1 i) (ω.1 (rot i)) (labelAt G ω i) (pairAt G ω i) := (h i).1

lemma Success.step (h : Success G ω) (i : Step) :
    Entry G (ω.1 i.castSucc) (ω.1 i.succ) (labelAt G ω i.castSucc) (pairAt G ω i.castSucc) := by
  have he := h.entry i.castSucc
  rwa [rot_cast] at he

lemma Success.final (h : Success G ω) :
    Entry G (ω.1 last) (ω.1 0) (labelAt G ω last) (pairAt G ω last) := by
  have he := h.entry last
  rwa [rot_last] at he

def stream (G : SimpleGraph X) (ω : RingData X) : Word X := fun i => labelAt G ω i.castSucc

def newKey (G : SimpleGraph X) (j : Ix) (ω : RingData X) (i : Ix) : Key :=
  if i = last then ω.2 i
  else rank G (if i < j then ω.1 (rot i) else ω.1 i) (labelAt G ω i) (pairAt G ω i)

def readFrom (G : SimpleGraph X) (j : Ix) (ω : RingData X) : Source X :=
  (stream G ω, ω.1 j, newKey G j ω)

lemma newKey_step (G : SimpleGraph X) (j : Ix) (ω : RingData X) (i : Step) :
    newKey G j ω i.castSucc =
      rank G (if i.castSucc < j then ω.1 i.succ else ω.1 i.castSucc)
        (labelAt G ω i.castSucc) (pairAt G ω i.castSucc) := by
  rw [newKey,if_neg (Fin.castSucc_ne_last i),rot_cast]

lemma through {x y u v b c : X} {p q : X × X}
    (h : Entry G x b u p) (h' : Entry G y c v q) (hx : x = y) (hb : b = c)
    (he : rank G x b p = rank G y c q) : u = v ∧ p = q := by
  subst y c
  exact h.key_unique h' he

lemma travel {j : Ix} (h : Success G ω) (h' : Success G η)
    (e : readFrom G j ω = readFrom G j η) :
    ∀ i : Step, (if i.castSucc < j then ω.1 i.succ = η.1 i.succ else
      ω.1 i.castSucc = η.1 i.castSucc) →
      (if i.castSucc < j then ω.1 i.castSucc = η.1 i.castSucc else ω.1 i.succ = η.1 i.succ)
        ∧ pairAt G ω i.castSucc = pairAt G η i.castSucc := by
  intro i
  have hb : labelAt G ω i.castSucc = labelAt G η i.castSucc :=
    congrFun (congrArg Prod.fst e) i
  have he : newKey G j ω i.castSucc = newKey G j η i.castSucc :=
    congrFun (congrArg (fun z => z.2.2) e) i.castSucc
  rw [newKey_step,newKey_step] at he
  by_cases ht : i.castSucc < j
  · simp only [if_pos ht] at he ⊢
    intro hv
    exact through (h.step i).swap.turn (h'.step i).swap.turn hv hb he
  · simp only [if_neg ht] at he ⊢
    intro hv
    exact through (h.step i).turn (h'.step i).turn hv hb he

lemma positions_unique {j : Ix} (h : Success G ω) (h' : Success G η)
    (e : readFrom G j ω = readFrom G j η) : ω.1 = η.1 := by
  have he : ω.1 j = η.1 j := congrArg (fun z => z.2.1) e
  have hf (i : Ix) : j ≤ i → ω.1 i = η.1 i := by
    induction i using Fin.induction with
    | zero =>
      intro hi
      rwa [show (0:Ix) = j from le_antisymm (Fin.zero_le _) hi]
    | succ i ih =>
      intro hi
      by_cases hj : i.castSucc < j
      · have hv : i.val < j.val := hj
        have hu : j.val ≤ i.val+1 := hi
        rwa [show i.succ = j from Fin.ext (show i.val+1 = j.val by omega)]
      · have ht := travel h h' e i
        simp only [if_neg hj] at ht
        exact (ht (ih (le_of_not_gt hj))).1
  have hb (i : Ix) : i ≤ j → ω.1 i = η.1 i := by
    induction i using Fin.reverseInduction with
    | last =>
      intro hi
      exact hf _ (Fin.le_last _)
    | cast i ih =>
      intro hi
      by_cases hj : i.castSucc < j
      · have ht := travel h h' e i
        simp only [if_pos hj] at ht
        exact (ht (ih (show i.val + 1 ≤ j.val from hj))).1
      · exact hf _ (le_of_not_gt hj)
  funext i
  exact (le_total i j).elim (hb i) (hf i)

lemma read_inj (G : SimpleGraph X) (j : Ix) (ω η : RingData X)
    (h : Success G ω) (h' : Success G η) (e : readFrom G j ω = readFrom G j η) : ω = η := by
  have he := positions_unique h h' e
  apply Prod.ext he
  funext i
  cases i using Fin.lastCases with
  | last =>
    have hf : newKey G j ω last = newKey G j η last :=
      congrFun (congrArg (fun z => z.2.2) e) last
    simpa only [newKey,if_true] using hf
  | cast i =>
    have ht := travel h h' e i (by split <;> rw [he])
    have h₁ : rank G (ω.1 i.castSucc) (ω.1 (rot i.castSucc)) (pairAt G ω i.castSucc) =
        ω.2 i.castSucc := (h _).2
    have h₂ : rank G (η.1 i.castSucc) (η.1 (rot i.castSucc)) (pairAt G η i.castSucc) =
        η.2 i.castSucc := (h' _).2
    rw [← h₁,← h₂,he,ht.2]

end
end KWZ.Extract
