import KWZ.Degrees
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! # Deterministic bounds on the edges incident to a small set -/
namespace KWZ.Trim
open SimpleGraph Finset Fixed Transition Codegree
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] {G F : SimpleGraph X} {s t : Finset X} {D : ℝ}

def cut (G : SimpleGraph X) (s t : Finset X) :=
  ∑ x ∈ s, ∑ y ∈ t, pay (G.Adj x y) 1

def restrictTo (G : SimpleGraph X) (s : Finset X) : SimpleGraph s where
  Adj x y := G.Adj x.val y.val
  symm _ _ := fun h => G.symm h
  loopless _ := G.irrefl

omit [Fintype X] in
lemma free_of_map {K : SimpleGraph Y} (hk : H.Free K) (f : X → Y) (hi : Function.Injective f)
    (hm : ∀ x y, G.Adj x y → K.Adj (f x) (f y)) : H.Free G := by
  rintro ⟨φ⟩
  apply hk
  refine ⟨⟨⟨fun x => f (φ x),?_⟩,hi.comp φ.injective⟩⟩
  intro x y h
  exact hm _ _ (φ.toHom.map_adj h)

omit [Fintype X] in
lemma free_sub (h : H.Free G) (hle : F ≤ G) : H.Free F :=
  free_of_map h id Function.injective_id (fun _ _ h => hle h)

omit [Fintype X] in
lemma free_restrict (h : H.Free G) (s : Finset X) : H.Free (restrictTo G s) :=
  free_of_map h Subtype.val Subtype.val_injective (fun _ _ h => h)

omit [Fintype X] in
lemma cut_square (G : SimpleGraph X) (s : Finset X) :
    cut G s s = arcs (restrictTo G s) := by
  unfold cut
  rw [sum_subtype s (p := fun x => x ∈ s) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro x _
  rw [sum_subtype s (p := fun x => x ∈ s) (fun _ => Iff.rfl)]
  rfl

omit [Fintype X] in
lemma cut_le (G : SimpleGraph X) {u : Finset X} (hs : s ⊆ u) (ht : t ⊆ u) :
    cut G s t ≤ arcs (restrictTo G u) := by
  rw [← cut_square]
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs
    (f := fun x => ∑ y ∈ t, pay (G.Adj x y) 1)
    (fun _ _ _ => sum_nonneg fun _ _ => pay_nonneg _ zero_le_one))
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg ht
    (fun _ _ _ => pay_nonneg _ zero_le_one)

omit [Fintype X] in
lemma cut_add (G : SimpleGraph X) (s : Finset X) {t u : Finset X} (ht : u ⊆ t) :
    cut G s t = cut G s (t \ u) + cut G s u := by
  unfold cut
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (Finset.sum_sdiff ht).symm

omit [Fintype X] in
lemma cut_blocks (G : SimpleGraph X) (s : Finset X) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ u : Finset X, #u ≤ 2*#s → arcs (restrictTo G u) ≤ a * #s) (t : Finset X) :
    cut G s t ≤ a * ((#t:ℝ) + #s) := by
  by_cases hs : s.Nonempty
  · have ht (u : Finset X) (hu : #u ≤ #s) : cut G s u ≤ a * #s :=
      (cut_le G (subset_union_left (s₂ := u)) (subset_union_right (s₁ := s))).trans
        (h _ ((card_union_le s u).trans (by omega)))
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      rcases le_total (#t) (#s) with hl|hr
      · exact (ht _ hl).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) ha)
      obtain ⟨u,hu,hc⟩ := exists_subset_card_eq hr
      have hi := ih (t \ u) (sdiff_ssubset hu (card_pos.mp (hc ▸ card_pos.mpr hs)))
      rw [cut_add G s hu]
      apply (add_le_add hi (ht u hc.le)).trans
      rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu),hc]
      exact le_of_eq (by ring)
  · rw [not_nonempty_iff_eq_empty] at hs
    subst s
    simp [cut,mul_nonneg ha (Nat.cast_nonneg _)]

lemma cut_one (G : SimpleGraph X) (s : Finset X) :
    cut G s univ = ∑ x, ∑ y, pay (x ∈ s ∧ G.Adj x y) 1 := by
  simp only [pay_and,← pay_sum]
  unfold cut
  rw [← show univ.filter (fun x => x ∈ s) = s by ext; simp, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ s <;> simp [pay,h]

def sat (F : SimpleGraph X) (D : ℝ) := univ.filter (fun x => D < deg F x + 1)

lemma soft_add (h : Cap F D) (u v : X) (hn : u ≠ v) (hu : u ∉ sat F D) (hv : v ∉ sat F D) :
    Cap (F ⊔ edge u v) D := by
  intro x
  simp only [sat,mem_filter,mem_univ,true_and,not_lt] at hu hv
  by_cases hx : x = u
  · subst x
    apply le_trans _ hu
    have hh := num_or (F.Adj u) (fun y => v = y)
    have he : num (fun y => v = y) = 1 := pay_choose v (fun _ => 1)
    rw [he] at hh
    apply le_trans _ hh
    apply num_mono
    intro y
    simp only [sup_adj,edge_adj]
    grind
  by_cases hx' : x = v
  · subst x
    apply le_trans _ hv
    have hh := num_or (F.Adj v) (fun y => u = y)
    have he : num (fun y => u = y) = 1 := pay_choose u (fun _ => 1)
    rw [he] at hh
    apply le_trans _ hh
    apply num_mono
    intro y
    simp only [sup_adj,edge_adj]
    grind
  · apply le_trans _ (h x)
    apply num_mono
    intro y
    simp [sup_adj,edge_adj,hx,hx']

theorem maximal_cap (G : SimpleGraph X) (hd : 0 ≤ D) :
    ∃ F : SimpleGraph X, F ≤ G ∧ Cap F D ∧
      ∀ x y, G.Adj x y → F.Adj x y ∨ x ∈ sat F D ∨ y ∈ sat F D := by
  let A : Set (SimpleGraph X) := {F | F ≤ G ∧ Cap F D}
  have h0 : (⊥ : SimpleGraph X) ∈ A := by
    refine ⟨bot_le,?_⟩
    intro x
    simp [deg,num,hd]
  obtain ⟨F,⟨hle,hc⟩,hm⟩ := (Set.toFinite A).exists_maximal ⟨⊥,h0⟩
  refine ⟨F,hle,hc,?_⟩
  intro x y h
  by_contra! he
  have hu : F ⊔ edge x y ∈ A :=
    ⟨sup_le hle ((edge_le_iff G).mpr (Or.inr h)),soft_add hc x y h.ne he.2.1 he.2.2⟩
  exact (lt_sup_edge F x y h.ne he.1).not_ge (hm hu le_sup_left)

lemma remove_bound (s : Finset X)
    (h : ∀ x y, G.Adj x y → F.Adj x y ∨ x ∈ s ∨ y ∈ s) :
    arcs G ≤ arcs F + 2*cut G s univ := by
  have hx (x y : X) : pay (G.Adj x y) 1 ≤ pay (F.Adj x y) 1 +
      (pay (x ∈ s ∧ G.Adj x y) 1 + pay (y ∈ s ∧ G.Adj y x) 1) := by
    have hu : G.Adj x y → F.Adj x y ∨ (x ∈ s ∧ G.Adj x y) ∨ (y ∈ s ∧ G.Adj y x) := by
      intro hp
      rcases h x y hp with he|he|he
      · exact Or.inl he
      · exact Or.inr (.inl ⟨he,hp⟩)
      · exact Or.inr (.inr ⟨he,hp.symm⟩)
    exact (pay_mono hu zero_le_one).trans ((pay_union _ _ zero_le_one).trans
      (add_le_add le_rfl (pay_union _ _ zero_le_one)))
  have hh := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => hx x y
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f := fun x y => pay (y ∈ s ∧ G.Adj y x) 1)] at hh
  rw [cut_one,two_mul]
  exact hh

lemma sat_bound (F : SimpleGraph X) (D : ℝ) :
    (#(sat F D):ℝ)*(D-1) ≤ arcs F := by
  have hx := sum_le_sum (s := sat F D) fun x hx =>
    (show D-1 ≤ deg F x by linarith only [(mem_filter.mp hx).2])
  rw [sum_const,nsmul_eq_mul] at hx
  exact hx.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => deg_nn F _))

end
end KWZ.Trim
