module

public import Audit.RichFrequency

/-! A blocked row may depend on the triple. Assignments on different sides are counted independently before excluding equality of the base rows. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} {T : Finset (Tri W)} {P d r s M : ℕ} {G : SimpleGraph W}
    (A : Cover G T false P M s (2*r)) (B : Cover G T true P M s (2*r))
    (F : Tri W → Finset W)

def options (u : Tri W) := Pairing.choices (fresh A (pt false u) (F u))
  (fun a => fresh B (pt true u) (insert (base a) (F u)))

theorem options_size {u : Tri W} (hu : u ∈ high T s) (hf : (F u).card < r) :
    (s*r)^2 ≤ (options A B F u).card := by
  rw [sq]
  exact Low.choices_ge _ _ (fresh_size _ hf.le hu)
    (fun _ _ => fresh_size _ ((card_insert_le _ _).trans hf) hu)

theorem option_info {u : Tri W} (hu : u ∈ T) {a b : Place W}
    (hp : (a,b) ∈ options A B F u) :
    (a,b) ∈ A.labels ×ˢ B.labels ∧
    pt false u ∈ A.people a ∧ pt true u ∈ B.people b ∧
    G.Adj (pt false u) (base a) ∧ G.Adj (pt true u) (base b) ∧
    base a ∉ F u ∧ base b ∉ F u ∧ base a ≠ base b := by
  obtain ⟨ha,hb⟩ := Pairing.mem_choices.mp hp
  obtain ⟨ha,h₁⟩ := mem_filter.mp ha
  obtain ⟨hb,h₂⟩ := mem_filter.mp hb
  obtain ⟨hx,hu₁,had⟩ := A.use _ (mem_image_of_mem _ hu) a ha
  obtain ⟨hy,hu₂,hbd⟩ := B.use _ (mem_image_of_mem _ hu) b hb
  exact ⟨mem_product.mpr ⟨hx,hy⟩,hu₁,hu₂,had,hbd,h₁,
    fun he => h₂ (mem_insert_of_mem he),fun he => h₂ (mem_insert.mpr (Or.inl he.symm))⟩

def assigned (e : Place W × Place W) := (high T s).filter fun u => e ∈ options A B F u

theorem double_count (hf : ∀ u ∈ T, (F u).card < r) :
    (high T s).card*(s*r)^2 ≤ ∑ e ∈ A.labels ×ˢ B.labels, (assigned A B F e).card := by
  unfold assigned
  rw [Count.exchange (A.labels ×ˢ B.labels) (high T s) (fun u e => e ∈ options A B F u)]
  rw [show (high T s).card*(s*r)^2 = ∑ _ ∈ high T s,(s*r)^2 by simp]
  apply sum_le_sum
  intro u hu
  have ht := (mem_filter.mp hu).1
  apply le_trans (options_size A B F hu (hf _ ht))
  exact card_le_card fun e he => mem_filter.mpr ⟨(option_info A B F ht he).1,he⟩

theorem peak (h : Groups T P d) (ht : 0 < T.card) (hs : 0 < s) (hr : 0 < r)
    (hj : 4*P*s ≤ T.card) (hf : ∀ u ∈ T, (F u).card < r) :
    ∃ e ∈ A.labels ×ˢ B.labels, T.card*(s*r)^2 ≤
      2*(A.labels.card*B.labels.card)*(assigned A B F e).card := by
  have hl := high_size h hj
  have hu := double_count A B F hf
  have hn : (A.labels ×ˢ B.labels).Nonempty := by
    have he : 0 < (high T s).card := by omega
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,sum_empty] at hu
    exact (by positivity : 0 < (high T s).card*(s*r)^2).not_ge hu
  obtain ⟨e,he,hmax⟩ := exists_max_image _ (fun e => (assigned A B F e).card) hn
  refine ⟨e,he,?_⟩
  have hv := hu.trans (sum_le_card_nsmul _ _ _ hmax)
  rw [card_product,smul_eq_mul] at hv
  rw [mul_assoc 2]
  exact (Nat.mul_le_mul_right _ hl).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hv)

end Turaudit.Rich
