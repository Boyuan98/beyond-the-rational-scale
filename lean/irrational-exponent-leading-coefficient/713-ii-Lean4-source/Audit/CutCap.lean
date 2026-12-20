module

public import Audit.Target
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Finset.Powerset

/-! A finite maximum-cut and degree-truncation argument for §2.3. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cap
open SimpleGraph Finset
open scoped Classical

variable {V : Type*}

def cut (G : SimpleGraph V) (c : V → Bool) :=
  G.between {v | c v = true} {v | c v = false}

theorem cut_le (G : SimpleGraph V) (c : V → Bool) : cut G c ≤ G :=
  SimpleGraph.between_le

theorem cut_bip (G : SimpleGraph V) (c : V → Bool) : (cut G c).IsBipartite :=
  between_isBipartite (Set.disjoint_left.mpr (by simp))

def flipAt (x : V) (c : V → Bool) : V → Bool :=
  fun v => if v = x then !(c v) else c v

theorem flip_inv (x : V) : Function.Involutive (flipAt x) := by
  intro c
  funext v
  by_cases h : v = x <;> simp [flipAt,h]

variable [Fintype V]

theorem cuts_one_edge (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    2 * (∑ c : V → Bool, if e ∈ (cut G c).edgeFinset then 1 else 0) =
    Fintype.card (V → Bool) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have ha : G.Adj x y := by simpa using he
    let w : (V → Bool) → ℕ := fun c => if s(x,y) ∈ (cut G c).edgeFinset then 1 else 0
    have hcut : ∀ c, s(x,y) ∈ (cut G c).edgeFinset ↔ c x ≠ c y := by
      intro c
      rw [mem_edgeFinset,mem_edgeSet]
      unfold cut
      cases h : c x <;> cases h' : c y <;> simp [between_adj,ha,h,h']
    have hw : ∀ c, w c + w (flipAt x c) = 1 := by
      intro c
      have hn := ha.ne.symm
      simp only [w, hcut]
      cases h : c x <;> cases h' : c y <;> simp [flipAt,h,h',hn]
    have heq : (∑ c, w c) = ∑ c, w (flipAt x c) :=
      (Fintype.sum_equiv (flip_inv x).toPerm (fun c => w (flipAt x c)) w (fun _ => rfl)).symm
    change 2 * (∑ c, w c) = _
    rw [two_mul] -- compute by pairing each colouring with its flip
    calc
      _ = (∑ c, w c) + (∑ c, w (flipAt x c)) := congrArg ((∑ c, w c) + ·) heq
      _ = _ := by rw [← sum_add_distrib]; simp [hw]

theorem half_cut (G : SimpleGraph V) :
    ∃ B : SimpleGraph V, B ≤ G ∧ B.IsBipartite ∧
      G.edgeFinset.card ≤ 2 * B.edgeFinset.card := by
  classical
  let w := fun (c : V → Bool) e => if e ∈ (cut G c).edgeFinset then (1 : ℕ) else 0
  have hsum : ∀ c, ∑ e ∈ G.edgeFinset, w c e = (cut G c).edgeFinset.card := by
    intro c
    unfold w
    rw [← Finset.card_filter]
    congr 1
    ext e
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun h => (edgeFinset_subset_edgeFinset.mpr (cut_le G c)) h)
  have ht : (∑ c, 2*(cut G c).edgeFinset.card) =
      Fintype.card (V → Bool) * G.edgeFinset.card := by
    simp_rw [← hsum,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ ∈ G.edgeFinset, Fintype.card (V → Bool) := by
        apply sum_congr rfl
        intro e h
        rw [← Finset.mul_sum]
        exact cuts_one_edge G e h
      _ = _ := by simp [mul_comm]
  obtain ⟨c,_,hh⟩ := exists_max_image (univ : Finset (V → Bool))
    (fun c => 2*(cut G c).edgeFinset.card) univ_nonempty
  refine ⟨cut G c,cut_le _ _,cut_bip _ _,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := V → Bool))
  rw [← ht]
  simpa using (sum_le_sum hh)

omit [Fintype V] in
theorem degree_irrel (G : SimpleGraph V) (v : V) (a b : Fintype (G.neighborSet v)) :
    @degree _ G v a = @degree _ G v b := by rw [Subsingleton.elim a b]

theorem degree_added {G : SimpleGraph V} {x y : V} (v : V) :
    (G ⊔ edge x y).degree v ≤ G.degree v + 1 := by
  let w := if v = x then y else x
  have h : (G ⊔ edge x y).neighborFinset v ⊆ insert w (G.neighborFinset v) := by
    intro z hz
    rw [mem_neighborFinset,sup_adj,edge_adj] at hz
    rw [mem_insert,mem_neighborFinset]
    rcases hz with h|⟨(⟨h1,h2⟩|⟨h1,h2⟩),h3⟩
    · exact Or.inr h
    · left; simp only [w,ite_eq_left h1,h2]
    · left; have hn : v ≠ x := by rw [← h2];exact h3
      simp only [w,ite_eq_right hn,h2]
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact (card_le_card h).trans (card_insert_le _ _)

theorem degree_other {G : SimpleGraph V} {v x y : V} (hx : v ≠ x) (hy : v ≠ y) :
    (G ⊔ edge x y).degree v ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply card_le_card
  intro z hz
  simpa [sup_adj,edge_adj,hx,hy] using hz

set_option maxHeartbeats 600000 in
theorem truncate (B : SimpleGraph V) (D : ℕ) :
    ∃ J : SimpleGraph V, J ≤ B ∧ (∀ v, J.degree v ≤ D) ∧
      ∀ x y, B.Adj x y → ¬ J.Adj x y → J.degree x = D ∨ J.degree y = D := by
  classical
  let ok := fun J : SimpleGraph V => J ≤ B ∧ ∀ v, J.degree v ≤ D
  have hem : ∃ J, ok J := by
    refine ⟨⊥,bot_le,?_⟩
    intro v
    rw [← card_neighborFinset_eq_degree]
    simp
  have hm : ∃ J, ok J ∧ ∀ K, ok K → J ≤ K → K ≤ J := by
    obtain ⟨J,_,hJ⟩ := (exists_isExtremal_iff_exists ok).mpr hem
    exact ⟨J,hJ.prop,fun _ hK hjk => ((hJ.le_iff_eq hK).mp hjk).ge⟩
  obtain ⟨J,⟨hsub,hd⟩,hmax⟩ := hm
  refine ⟨J,hsub,hd,?_⟩
  intro x y hxy hmiss
  by_contra! h
  have hx : J.degree x < D := lt_of_le_of_ne (hd x) h.1
  have hy : J.degree y < D := lt_of_le_of_ne (hd y) h.2
  have he : ok (J ⊔ edge x y) := by
    refine ⟨sup_le hsub ((B.edge_le_iff).mpr (Or.inr hxy)),?_⟩
    intro z
    by_cases hzx : z = x
    · subst z; exact (degree_irrel _ _ _ _).trans_le
        ((degree_added (G:=J) (x:=x) (y:=y) x).trans (Nat.succ_le_of_lt hx))
    by_cases hzy : z = y
    · subst z; exact (degree_irrel _ _ _ _).trans_le
        ((degree_added (G:=J) (x:=x) (y:=y) y).trans (Nat.succ_le_of_lt hy))
    exact (degree_irrel _ _ _ _).trans_le ((degree_other (G:=J) hzx hzy).trans (hd z))
  have hle : edge x y ≤ J := by
    exact le_trans le_sup_right (hmax _ he le_sup_left)
  exact hmiss ((J.edge_le_iff.mp hle).resolve_left hxy.ne)

def saturated (J : SimpleGraph V) (D : ℕ) := univ.filter (fun x => J.degree x = D)

theorem saturation_size (J : SimpleGraph V) (D : ℕ) :
    (saturated J D).card * D ≤ 2 * J.edgeFinset.card := by
  calc
    _ = ∑ _ ∈ saturated J D, D := by simp
    _ = ∑ v ∈ saturated J D, J.degree v := by
      apply sum_congr rfl
      intro v hv
      exact (mem_filter.mp hv).2.symm
    _ ≤ ∑ v, J.degree v := sum_le_sum_of_subset (subset_univ _)
    _ = _ := J.sum_degrees_eq_twice_card_edges

end Turaudit.Cap
