import KWZ.ShortTrial

/-! # Collision estimates after exposing one fresh endpoint -/
namespace KWZ.Short
open SimpleGraph Extract Finset Uniform Codegree
open scoped Classical
noncomputable section

inductive Spot where
  | base
  | mark
  | first
  | second
deriving DecidableEq, Fintype

variable {X : Type} [Fintype X] {G : SimpleGraph X} {ω : RingData X} {ε : ℝ}

def atSpot (G : SimpleGraph X) (ω : RingData X) (i : Ix) : Spot → X
  | .base => ω.1 i
  | .mark => labelAt G ω i
  | .first => (pairAt G ω i).1
  | .second => (pairAt G ω i).2

def inDec (G : SimpleGraph X) (ω : RingData X) (i : Ix) (a : X) :=
  a = labelAt G ω i ∨ a = (pairAt G ω i).1 ∨ a = (pairAt G ω i).2

def appears (G : SimpleGraph X) (ω : RingData X) (i : Ix) (a : X) :=
  a = ω.1 i ∨ inDec G ω i a

def nonlabel (G : SimpleGraph X) (ω : RingData X) (i : Ix) (a : X) :=
  a = ω.1 i ∨ a = (pairAt G ω i).1 ∨ a = (pairAt G ω i).2

def possible (G : SimpleGraph X) (a b y : X) :=
  G.Adj a y ∨ ∃ k : Key, (decode G b a k).1 = y

lemma _root_.KWZ.Extract.Entry.short_possible {a b y z : X} {q : X × X} (h : Entry G b y z q)
    (ha : a = z ∨ a = q.1 ∨ a = q.2) : Short.possible G a b y := by
  rcases ha with ha|ha|ha <;> subst a
  · exact Or.inr ⟨rank G b z q,congrArg Prod.fst (decode_of_entry h.turn)⟩
  · exact Or.inl h.relation.2.2.2.1.symm
  · exact Or.inl h.relation.2.2.2.2.symm

lemma Success.distinct (h : Success G ω) (i : Ix) :
    Function.Injective (atSpot G ω i) := by
  have he := (h.entry i).all_distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at he
  intro s t
  cases s <;> cases t <;> simp only [atSpot] <;> grind

lemma Success.miss_next (h : Success G ω) (i : Ix) (t : Spot) :
    atSpot G ω i t ≠ ω.1 (rot i) := by
  have he := (h.entry i).all_distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at he
  cases t <;> simp only [atSpot] <;> grind

lemma atSpot_mem (G : SimpleGraph X) (ω : RingData X) (i : Ix) (s : Spot) :
    appears G ω i (atSpot G ω i s) := by
  cases s <;> simp [appears,inDec,atSpot]

lemma nonlabel_spot (G : SimpleGraph X) (ω : RingData X) (i : Ix) (s : Spot) (hs : s ≠ .mark) :
    nonlabel G ω i (atSpot G ω i s) := by
  cases s <;> simp_all [nonlabel,atSpot]

lemma update_outside (G : SimpleGraph X) (v : Ix → X) (k : Keys) {i j : Ix}
    (h : j ≠ i) (h' : j ≠ rot i) (y : X) (s : Spot) :
    atSpot G (Function.update v j y,k) i s = atSpot G (v,k) i s := by
  cases s <;> simp only [atSpot,labelAt,pairAt,dec,Function.update_of_ne h.symm,
    Function.update_of_ne h'.symm]

variable [Nonempty X]

lemma Near.fixed (h : Near G ε) (a : X) : rate (fun t => a = t) ≤ ε := by
  rw [rate_point,div_le_iff₀ (size_pos _)]
  exact h.scale

lemma Near.adj (h : Near G ε) (a : X) : rate (G.Adj a) ≤ ε :=
  (rate_div _).mpr (h.sparse _)

lemma Near.possible (h : Near G ε) (a b : X) : rate (Short.possible G a b) ≤ 7*ε := by
  have hr := rate_union (p := fun k (y : X) => (decode G b a k).1 = y)
    (fun k => h.fixed _)
  have hs : size Key = 6 := by simp [Key,size]
  rw [hs] at hr
  apply (rate_or _ _).trans
  linarith only [h.adj a,hr]

lemma Near.hit_base (h : Near G ε) {i j : Ix} (hij : i ≠ j) (s : Spot) :
    rate (fun ω : RingData X => Success G ω ∧ atSpot G ω i s = ω.1 j) ≤ ε := by
  by_cases hr : j = rot i
  · subst j
    rw [rate_zero_of_false (fun ω hh => hh.1.miss_next _ _ hh.2)]
    exact h.pos.le
  apply rate_reverse
  intro k
  apply rate_update j
  intro v
  apply le_trans _ (h.fixed (atSpot G (v,k) i s))
  apply rate_le
  rintro y ⟨_,hy⟩
  simpa only [update_outside G v k hij.symm hr, Function.update_self] using hy

lemma Near.hit_dec (h : Near G ε) {i j : Ix} (hij : i ≠ j) (s : Spot) :
    rate (fun ω : RingData X => Success G ω ∧ inDec G ω j (atSpot G ω i s)) ≤ 7*ε := by
  apply rate_reverse
  intro k
  rcases outside hij with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · apply rate_update j
    intro v
    apply le_trans _ (h.possible (atSpot G (v,k) i s) (v (rot j)))
    apply rate_le
    rintro y ⟨hs,hy⟩
    have he := (hs.entry j).swap.short_possible (a := atSpot G (Function.update v j y,k) i s) hy
    simpa only [update_outside G v k h₁ h₂,Function.update_self,
      Function.update_of_ne (ne_rot j).symm] using he
  · apply rate_update (rot j)
    intro v
    apply le_trans _ (h.possible (atSpot G (v,k) i s) (v j))
    apply rate_le
    rintro y ⟨hs,hy⟩
    have he := (hs.entry j).short_possible (a := atSpot G (Function.update v (rot j) y,k) i s) hy
    simpa only [update_outside G v k h₁ h₂,Function.update_self,
      Function.update_of_ne (ne_rot j)] using he

def clash (G : SimpleGraph X) (ω : RingData X) :=
  ∃ i j s, i ≠ j ∧ Success G ω ∧ appears G ω j (atSpot G ω i s)

lemma Near.clash (h : Near G ε) : rate (Short.clash G) ≤ 512 * ε := by
  let p := fun i j s (ω : RingData X) =>
    i ≠ j ∧ Success G ω ∧ appears G ω j (atSpot G ω i s)
  have hx (i j : Ix) (s : Spot) : rate (p i j s) ≤ 8 * ε := by
    by_cases hij : i = j
    · subst j
      rw [rate_zero_of_false (fun _ hu => hu.1 rfl)]
      exact mul_nonneg (by norm_num) h.pos.le
    · have hb := h.hit_base hij s
      have hd := h.hit_dec hij s
      rw [show 8*ε=ε+7*ε by ring]
      apply le_trans _ (add_le_add hb hd)
      apply rate_cover
      rintro ω ⟨_,hs,ha|ha⟩
      · exact Or.inl ⟨hs,ha⟩
      · exact Or.inr ⟨hs,ha⟩
  have ht := rate_union fun i => rate_union fun j => rate_union (hx i j)
  have h₁ : size Spot = 4 := by
    rw [size,show Fintype.card Spot = 4 by decide]
    norm_num
  have h₂ : size Ix = 4 := by simp [Ix,size]
  exact ht.trans_eq (by rw [h₁,h₂]; ring)

end
end KWZ.Short
