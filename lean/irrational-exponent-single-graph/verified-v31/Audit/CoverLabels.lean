module

public import Audit.Switch
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod

/-! §9.2. Cover all ordered pairs, including diagonals, by comparison
labels. No transitivity or equivalence relation is used. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Labels
open Finset
open scoped Classical

variable {X Y C : Type*} [Fintype X] [Fintype Y]

def apart (A : X → Finset Y) (S : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (A x) (A y)

omit [Fintype Y] in
theorem maximal_cover [DecidableEq Y] (A : X → Finset Y) (h : ∀ x, (A x).Nonempty) :
    ∃ S : Finset X, apart A S ∧ ∀ x : X, ∃ y : S, (A x ∩ A y.val).Nonempty := by
  let F := (univ : Finset X).powerset.filter (apart A)
  have hF : F.Nonempty := ⟨∅, by simp [F,apart]⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image F card hF
  have hA := (mem_filter.mp hS).2
  refine ⟨S,hA,?_⟩
  intro x
  by_cases hx : x ∈ S
  · exact ⟨⟨x,hx⟩,by simpa using h x⟩
  by_contra! he
  have hs : ∀ y ∈ S, Disjoint (A x) (A y) := by
    intro y hy
    exact disjoint_iff_inter_eq_empty.mpr (he ⟨y,hy⟩)
  have hi : insert x S ∈ F := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (subset_univ _),?_⟩
    intro a ha b hb hn
    rcases mem_insert.mp ha with ea|ha' <;> rcases mem_insert.mp hb with eb|hb'
    · exact (hn (ea.trans eb.symm)).elim
    · subst a;exact hs _ hb'
    · subst b;exact (hs _ ha').symm
    · exact hA _ ha' _ hb' hn
  have hle := hmax _ hi
  rw [card_insert_of_notMem hx] at hle
  omega

omit [Fintype X] in
theorem cover_size (A : X → Finset Y) (S : Finset X) (b : ℕ)
    (h : apart A S) (hs : ∀ x, b ≤ 2*(A x).card) :
    S.card*b ≤ 2*Fintype.card Y := by
  have hdis : (S : Set X).PairwiseDisjoint A := by
    intro i hi j hj hne
    exact h i hi j hj hne
  have he := card_le_univ (S.biUnion A)
  rw [card_biUnion hdis] at he
  have hh := sum_le_sum (s:=S) (fun x _ => hs x)
  rw [← mul_sum,sum_const,smul_eq_mul] at hh
  exact hh.trans (Nat.mul_le_mul_left _ he)

variable [Fintype C]

structure Partial (X C : Type*) where
  good : X → X → Prop
  tag : X → X → C
  off : ∀ x y, good x y → x ≠ y
  inj : ∀ x y z, good x y → good x z → tag x y = tag x z → y=z

def both (K : Partial X C) (p : X × X) :=
  univ.filter fun z => K.good p.1 z ∧ K.good p.2 z

def marks (K : Partial X C) (p : X × X) :=
  (both K p).image (fun z => (K.tag p.1 z,K.tag p.2 z))

def miss (K : Partial X C) (x : X) := univ.filter fun z => ¬ K.good x z

omit [Fintype C] in
theorem marks_large (K : Partial X C) (h : ∀ x, 4*(miss K x).card ≤ Fintype.card X)
    (p : X × X) : Fintype.card X ≤ 2*(marks K p).card := by
  have hi : Set.InjOn (fun z => (K.tag p.1 z,K.tag p.2 z)) (both K p) := by
    intro y hy z hz he
    exact K.inj _ y z (mem_filter.mp hy).2.1 (mem_filter.mp hz).2.1 (congrArg Prod.fst he)
  unfold marks
  rw [card_image_iff.mpr hi]
  have hs : univ ⊆ both K p ∪ (miss K p.1 ∪ miss K p.2) := by
    intro x _
    by_cases he : K.good p.1 x <;> by_cases hf : K.good p.2 x <;>
      simp [both,miss,he,hf]
  have ht := (card_le_card hs).trans (card_union_le _ _)
  rw [card_univ] at ht
  have hu := card_union_le (miss K p.1) (miss K p.2)
  have h₁ := h p.1
  have h₂ := h p.2
  omega

def represents (K : Partial X C) (p r : X × X) :=
  ∃ z z' : X, K.good p.1 z ∧ K.good p.2 z ∧ K.good r.1 z' ∧ K.good r.2 z' ∧
    K.tag p.1 z = K.tag r.1 z' ∧ K.tag p.2 z = K.tag r.2 z'

omit [Fintype C] in
theorem of_inter (K : Partial X C) {p r : X × X} (h : (marks K p ∩ marks K r).Nonempty) :
    represents K p r := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨a,b⟩ := mem_inter.mp hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp a
  obtain ⟨z',hz',he⟩ := mem_image.mp b
  exact ⟨z,z',(mem_filter.mp hz).2.1,(mem_filter.mp hz).2.2,
    (mem_filter.mp hz').2.1,(mem_filter.mp hz').2.2,Prod.mk.inj he.symm⟩

theorem labels [Nonempty X] (K : Partial X C)
    (h : ∀ x, 4*(miss K x).card ≤ Fintype.card X) :
    ∃ S : Finset (X × X), S.card*Fintype.card X ≤ 2*Fintype.card C^2 ∧
      ∃ label : X × X → S, ∀ p p', label p = label p' →
        ∃ r, represents K p r ∧ represents K p' r := by
  have hsize := marks_large K h
  have hn : ∀ p, (marks K p).Nonempty := by
    intro p
    have := hsize p
    have h₀ : 0 < Fintype.card X := Fintype.card_pos
    exact card_pos.mp (by omega)
  obtain ⟨S,hS,hc⟩ := maximal_cover (marks K) hn
  choose label hlabel using hc
  refine ⟨S,?_,label,?_⟩
  · simpa only [Fintype.card_prod,sq] using cover_size (marks K) S _ hS hsize
  · intro p p' he
    exact ⟨(label p).val,of_inter K (hlabel p),
      of_inter K (by rw [he];exact hlabel p')⟩

end Turaudit.Labels
