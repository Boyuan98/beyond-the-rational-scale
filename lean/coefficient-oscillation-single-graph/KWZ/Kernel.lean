import KWZ.Regular

/-!
# The six-slot kernel
We keep both orientations of each witness pair. A slot is always
recomputed from the actual witnesses when the input pair changes.
-/
namespace KWZ.Extract
open SimpleGraph Finset Codegree Stability
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {G : SimpleGraph X} {p q : X × X} {x y z t : X}

abbrev Key := Fin 6
abbrev Decoration (X : Type) := X × X × X

lemma card_three (h : r G p = 3) : #(S G p) = 3 := by
  rw [r_card] at h
  exact_mod_cast h

lemma third_exists (_hj : joined G (x,y) q) (hq : r G q = 3) :
    ∃ z, common G z q ∧ z ≠ x ∧ z ≠ y := by
  have hl : #({x,y} : Finset X) < #(S G q) := by
    rw [card_three hq]
    have hn := card_insert_le x ({y} : Finset X)
    rw [card_singleton] at hn
    omega
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card hl
  simp only [mem_insert,mem_singleton,not_or] at hz'
  exact ⟨z,(mem_S _ _ _).mp hz,hz'⟩

lemma basic.card (h : basic G p) : Fintype.card {q // joined G p q} = 6 := by
  have ht := joined_num G h.1
  rw [h.2,num_eq] at ht
  rw [Fintype.card_subtype]
  exact_mod_cast (show (#(univ.filter (joined G p)):ℝ) = 6 by linarith)

def slots (h : basic G p) : {q // joined G p q} ≃ Key :=
  Fintype.equivFinOfCardEq h.card

def rank (G : SimpleGraph X) (x y : X) (q : X × X) : Key :=
  if h : basic G (x,y) ∧ joined G (x,y) q then slots h.1 ⟨q,h.2⟩ else 0

lemma rank_eq (hb : basic G (x,y)) (hq : joined G (x,y) q) :
    rank G x y q = slots hb ⟨q,hq⟩ := by rw [rank,dif_pos ⟨hb,hq⟩]

lemma basic.any (hb : basic G (x,y)) (a : Key) :
    ∃ q, joined G (x,y) q ∧ rank G x y q = a := by
  obtain ⟨⟨q,hq⟩,he⟩ := (slots hb).surjective a
  exact ⟨q,hq,(rank_eq hb hq).trans he⟩

structure Entry (G : SimpleGraph X) (x y z : X) (q : X × X) : Prop where
  relation : joined G (x,y) q
  good : regular G q
  third : common G z q
  left : z ≠ x
  right : z ≠ y

lemma Entry.first (h : Entry G x y z q) : basic G (x,y) :=
  h.good.2 _ ((join_flip G _ _).mp h.relation)

lemma Entry.distinct (h : Entry G x y z q) : x ≠ y := h.relation.1

lemma Entry.swap (h : Entry G x y z q) : Entry G y x z q :=
  ⟨⟨h.distinct.symm,h.relation.2.1,h.relation.2.2.2,h.relation.2.2.1⟩,
    h.good,h.third,h.right,h.left⟩

lemma Entry.turn (h : Entry G x y z q) : Entry G x z y q :=
  ⟨⟨h.left.symm,h.relation.2.1,h.relation.2.2.1,h.third⟩,
    h.good,h.relation.2.2.2,h.distinct.symm,h.right.symm⟩

lemma Entry.exact_set (h : Entry G x y z q) : S G q = {x,y,z} := by
  symm
  apply eq_of_subset_of_card_le
  · intro v hv
    rw [mem_S]
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact h.relation.2.2.1
    · exact h.relation.2.2.2
    · exact h.third
  · rw [card_three h.good.1.2]
    simp [h.distinct,h.left.symm,h.right.symm]

lemma Entry.only (h : Entry G x y z q) (ht : common G t q) :
    t = x ∨ t = y ∨ t = z := by
  have hx := (mem_S _ _ _).mpr ht
  rwa [h.exact_set,mem_insert,mem_insert,mem_singleton] at hx

lemma Entry.unique (h : Entry G x y z q) (h' : Entry G x y t q) : z = t := by
  rcases h.only h'.third with he|he|he
  · exact False.elim (h'.left he)
  · exact False.elim (h'.right he)
  · exact he.symm

lemma Entry.key_unique {q' : X × X} (h : Entry G x y z q) (h' : Entry G x y t q')
    (he : rank G x y q = rank G x y q') : z = t ∧ q = q' := by
  rw [rank_eq h.first h.relation,rank_eq h.first h'.relation] at he
  have hq : q = q' := congrArg Subtype.val ((slots h.first).injective he)
  subst q'
  exact ⟨h.unique h',rfl⟩

lemma Entry.all_distinct (h : Entry G x y z q) :
    [x,y,z,q.1,q.2].Nodup := by
  have hx := h.relation.2.2.1
  have hy := h.relation.2.2.2
  have hq : q.1 ≠ q.2 := h.relation.2.1
  simp [h.distinct,h.left.symm,h.right.symm,hx.1.ne,hx.2.ne,hy.1.ne,hy.2.ne,
    h.third.1.ne,h.third.2.ne,hq]

def Outputs (G : SimpleGraph X) (x y : X) (a : Key) (d : Decoration X) :=
  Entry G x y d.1 d.2 ∧ rank G x y d.2 = a

def decode (G : SimpleGraph X) (x y : X) (a : Key) : Decoration X :=
  if he : ∃ d, Outputs G x y a d then Classical.choose he else (x,x,x)

lemma decode_of_entry (h : Entry G x y z q) :
    decode G x y (rank G x y q) = (z,q) := by
  have he : ∃ d, Outputs G x y (rank G x y q) d := ⟨(z,q),h,rfl⟩
  rw [decode,dif_pos he]
  obtain ⟨h',ha⟩ := Classical.choose_spec he
  exact Prod.ext (h'.key_unique h ha).1 (h'.key_unique h ha).2

lemma eligible.decode (h : eligible G (x,y)) (a : Key) :
    Outputs G x y a (Extract.decode G x y a) := by
  obtain ⟨q,hq,he⟩ := h.1.1.any a
  have ht := h.2 q hq
  obtain ⟨z,hz,hxz,hyz⟩ := third_exists hq ht.1.2
  have h₁ : ∃ d, Outputs G x y a d := ⟨(z,q),⟨hq,ht,hz,hxz,hyz⟩,he⟩
  rw [Extract.decode,dif_pos h₁]
  exact Classical.choose_spec h₁

end
end KWZ.Extract
