module

public import Exact.Mutual

/-! Maximal disjoint source sets leave few directed edges uncovered. The number of charts is bounded independently of the host order. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Core PlaneModel Filter Real
open scoped Classical

set_option exponentiation.threshold 50000
variable {k B n b : ℕ} {θ : ℝ} {Y : Condition k} {G : SimpleGraph (Fin n)}

structure Atlas (k B : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) where
  I : Type
  [finite : Fintype I]
  S : I → Finset (Fin n)
  P : ∀ i, Patch k B θ G (S i)
  sep : ∀ i j, i≠j → Disjoint (S i) (S j)
  rest : vol G (univ \ univ.biUnion S) ≤ θ*mass k n

attribute [instance] Atlas.finite

def number (k : ℕ) (θ : ℝ) := 1/fraction k (margin θ)
theorem number_pos (k : ℕ) (hθ : 0<θ) : 0<number k θ :=
  one_div_pos.mpr (fraction_pos k (margin_pos hθ))

namespace Atlas

theorem exist (hk : Admissible k) (law : Mass.Law.{0,0} k) (hs : Strong Y b B)
    (hθ : 0<θ) (hθ' : θ≤1) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)), Capped hk Y b G →
      Nonempty (Atlas k B θ G) := by
  filter_upwards [eventually_gt_atTop 0, Patch.capture hk law hs hθ hθ'] with n hn hp
  intro G hg
  let M := univ.filter fun A : Finset (Finset (Fin n)) =>
    (A : Set (Finset (Fin n))).PairwiseDisjoint id ∧ ∀ S∈A, Nonempty (Patch k B θ G S)
  have h₀ : ∅∈M := by simp [M]
  obtain ⟨A,ha,hm⟩ := exists_max_image M Finset.card ⟨∅,h₀⟩
  obtain ⟨hd,hg'⟩ := (mem_filter.mp ha).2
  let S := fun i : ↥A => i.val
  let P := fun i : ↥A => Classical.choice (hg' _ i.property)
  have he (i j : ↥A) (h : i≠j) : Disjoint (S i) (S j) :=
    hd i.property j.property (fun e => h (Subtype.ext e))
  refine ⟨↥A,S,P,he,?_⟩
  by_contra! h
  obtain ⟨T,ht,⟨D⟩⟩ := hp G hg _ h.le
  have h₁ (U) (hu : U∈A) : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp (ht hx)).2 (mem_biUnion.mpr ⟨⟨U,hu⟩,mem_univ _,hx'⟩)
  have h₂ : T∉A := by
    intro hT
    have hpos := mul_pos (fraction_pos k (margin_pos hθ)) (by positivity : (0:ℝ)<n)
    have hne := card_pos.mp (Nat.cast_pos.mp (hpos.trans_le D.large))
    obtain ⟨x,hx⟩ := hne
    exact Finset.disjoint_left.mp (h₁ _ hT) hx hx
  have h₃ : insert T A∈M := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · rw [coe_insert]
      exact hd.insert (fun U hu _ => h₁ U hu)
    intro U hu
    rcases mem_insert.mp hu with rfl|h'
    · exact ⟨D⟩
    exact hg' _ h'
  have := hm _ h₃
  rw [card_insert_of_notMem h₂] at this
  omega

variable (A : Atlas k B θ G)

theorem apart (Q : Finset A.I) : (Q : Set A.I).PairwiseDisjoint A.S :=
  fun i _ j _ h => A.sep i j h

theorem bound (hn : 0<n) (hθ : 0<θ) : (Fintype.card A.I:ℝ) ≤ number k θ := by
  have hcard := card_le_univ (univ.biUnion A.S)
  rw [card_biUnion (A.apart _),Fintype.card_fin] at hcard
  have h : ∑ _ : A.I, fraction k (margin θ)*n ≤ (n:ℝ) :=
    (sum_le_sum fun i _ => (A.P i).large).trans (by exact_mod_cast hcard)
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc] at h
  rw [number,le_div_iff₀ (fraction_pos k (margin_pos hθ))]
  exact (mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<n)).mp (by simpa using h)

end Atlas
end Turaudit.Exact
