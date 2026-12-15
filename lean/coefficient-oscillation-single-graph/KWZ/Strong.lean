import KWZ.Kernel

/-! # Exact duality on covered pairs and involutive completion of rows -/
namespace KWZ.Extract
open SimpleGraph Finset Codegree Stability Equiv
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {G : SimpleGraph X} {x y z t : X}

def Strong (G : SimpleGraph X) (x y z : X) :=
  basic G (x,y) ∧ ∀ q, joined G (x,y) q → Entry G x y z q

def covered (G : SimpleGraph X) (p : X × X) := ∃ z, Strong G p.1 p.2 z

lemma Strong.entry (h : Strong G x y z) : ∃ q, Entry G x y z q := by
  obtain ⟨q,hq,_⟩ := h.1.any 0
  exact ⟨q,h.2 q hq⟩

lemma Strong.unique (h : Strong G x y z) (ht : Strong G x y t) : z = t := by
  obtain ⟨q,hq⟩ := h.entry
  exact hq.unique (ht.2 _ hq.relation)

lemma Strong.swap (h : Strong G x y z) : Strong G y x z := by
  obtain ⟨_,he⟩ := h.entry
  refine ⟨he.swap.first,?_⟩
  intro q hq
  exact (h.2 q ⟨h.1.1,hq.2.1,hq.2.2.2,hq.2.2.1⟩).swap

lemma Strong.sees (h : Strong G x y z) {v : X} (hv : common G v (x,y)) : G.Adj v z := by
  have hh : #({v} : Finset X) < #(S G (x,y)) := by rw [card_three h.1.2,card_singleton];decide
  obtain ⟨w,hw,hn⟩ := exists_mem_notMem_of_card_lt_card hh
  rw [mem_singleton] at hn
  have hw' := (mem_S _ _ _).mp hw
  have hq : joined G (x,y) (v,w) :=
    ⟨h.1.1,Ne.symm hn,⟨hv.1.symm,hw'.1.symm⟩,⟨hv.2.symm,hw'.2.symm⟩⟩
  exact (h.2 _ hq).third.1.symm

lemma Strong.same (h : Strong G x y z) : S G (x,y) = S G (x,z) := by
  obtain ⟨_,he⟩ := h.entry
  apply eq_of_subset_of_card_le
  · intro v hv
    have hw := (mem_S _ _ _).mp hv
    exact (mem_S _ _ _).mpr ⟨hw.1,h.sees hw⟩
  · rw [card_three he.turn.first.2,card_three h.1.2]

lemma Strong.turn (h : Strong G x y z) : Strong G x z y := by
  obtain ⟨_,he⟩ := h.entry
  refine ⟨he.turn.first,?_⟩
  intro q hq
  obtain ⟨hv,_,h₁,h₂⟩ := (join_flip _ _ _).mp hq
  have hu (v : X) (hs : common G v (x,z)) : common G v (x,y) := by
    rw [← mem_S,h.same,mem_S]
    exact hs
  have hq' : joined G (x,y) q :=
    (join_flip _ _ _).mpr ⟨hv,h.1.1,hu _ h₁,hu _ h₂⟩
  exact (h.2 _ hq').turn

def third (G : SimpleGraph X) (x y : X) :=
  if h : ∃ z, Strong G x y z then Classical.choose h else y

lemma Strong.value (h : Strong G x y z) : third G x y = z := by
  have hh : ∃ z, Strong G x y z := ⟨z,h⟩
  rw [third,dif_pos hh]
  exact Strong.unique (Classical.choose_spec hh) h

lemma third_invol (G : SimpleGraph X) (x : X) : Function.Involutive (third G x) := by
  intro y
  by_cases hc : ∃ z, Strong G x y z
  · obtain ⟨z,hz⟩ := hc
    rw [hz.value,hz.turn.value]
  · simp only [third,dif_neg hc]

def rows (G : SimpleGraph X) (x : X) : Perm X :=
  ⟨third G x,third G x,third_invol G x,third_invol G x⟩

lemma rows_invol (G : SimpleGraph X) (x y : X) : rows G x (rows G x y) = y :=
  third_invol G x y

lemma Strong.row (h : Strong G x y z) : rows G x y = z := h.value

lemma Strong.dual (h : Strong G x y z) : Stability.dual G (rows G) (x,y) := by
  have he := h.1.2
  rw [r_nat] at he
  have h₀ : coCount G (x,y) = 3 := by exact_mod_cast he
  obtain ⟨q,hq⟩ := h.entry
  have hh := (join_flip _ _ _).mp hq.relation
  refine ⟨h₀.ge,?_,q.1,q.2,hh.2.2.1,hh.2.2.2,?_⟩
  · intro w hw
    change G.Adj w (rows G x y)
    rw [h.row]
    exact h.sees hw
  · intro v hv hv'
    change v = x ∨ v = y ∨ v = rows G x y
    rw [h.row]
    exact hq.only ⟨hv.symm,hv'.symm⟩

lemma covered_symm {p : X × X} (h : covered G p) : rows G p.1 p.2 = rows G p.2 p.1 := by
  obtain ⟨z,hz⟩ := h
  exact hz.row.trans hz.swap.row.symm

lemma covered_value {q : X × X} (h : covered G (x,y)) (he : Entry G x y z q) :
    rows G x y = z ∧ rows G z x = y := by
  obtain ⟨t,ht⟩ := h
  have h' : Strong G x y t := ht
  have htz := he.unique (h'.2 _ he.relation)
  subst t
  exact ⟨h'.row,h'.turn.swap.row⟩

end
end KWZ.Extract
