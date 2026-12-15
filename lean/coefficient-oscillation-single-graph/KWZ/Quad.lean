import KWZ.Bands

/-!
# The four-point experiment
Weights use r² in the denominator. The exact falling factorial is
unnecessary and all six point pairs are symmetric.
-/
namespace KWZ.Codegree
open SimpleGraph Finset Transition
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {G : SimpleGraph X} {A D b T U Z : ℝ}

def ok (G : SimpleGraph X) (A : ℝ) (x y : X) := x ≠ y ∧ r G (x,y) ≤ A
def plain (G : SimpleGraph X) (q : X × X) (b x u z : X) :=
  Stability.common G b q ∧ Stability.common G x q ∧ Stability.common G u q ∧
  Stability.common G z q ∧ b ≠ x ∧ b ≠ u ∧ b ≠ z ∧ x ≠ u ∧ x ≠ z ∧ u ≠ z
def flat (G : SimpleGraph X) (A : ℝ) (q : X × X) (b x u z : X) :=
  Stability.common G b q ∧ Stability.common G x q ∧ Stability.common G u q ∧
  Stability.common G z q ∧ ok G A b x ∧ ok G A b u ∧ ok G A b z ∧
    ok G A x u ∧ ok G A x z ∧ ok G A u z

def unit4 (G : SimpleGraph X) (A : ℝ) (q : X × X) := (A^2 * (r G q)^2)⁻¹

def four (G : SimpleGraph X) (A : ℝ) : Weight X :=
  fun b x u e => pay (small G A e.1 ∧ flat G A e.1 b x u e.2) (unit4 G A e.1)

lemma unit4_nn (G : SimpleGraph X) (A : ℝ) (q : X × X) : 0 ≤ unit4 G A q := by
  unfold unit4; positivity

lemma ok_comm (G : SimpleGraph X) (A : ℝ) (x y : X) : ok G A y x ↔ ok G A x y := by
  rw [ok,ok,r_swap G y x,ne_comm]

lemma flat_rev (G : SimpleGraph X) (A : ℝ) (q : X × X) (b x u z : X) :
    flat G A q b x u z ↔ flat G A q b u x z := by
  unfold flat
  rw [ok_comm G A x u]
  tauto

lemma flat_first (G : SimpleGraph X) (A : ℝ) (q : X × X) (b x u z : X) :
    flat G A q b x u z ↔ flat G A q u x b z := by
  unfold flat
  rw [ok_comm G A b u,ok_comm G A b x,ok_comm G A x u]
  tauto

lemma flat_last (G : SimpleGraph X) (A : ℝ) (q : X × X) (b x u z : X) :
    flat G A q b x u z ↔ flat G A q z x u b := by
  unfold flat
  rw [ok_comm G A b z,ok_comm G A b x,ok_comm G A b u,ok_comm G A x z,ok_comm G A u z]
  tauto

lemma four_sound (G : SimpleGraph X) (A : ℝ) : Sound G (four G A) := by
  constructor
  · intro b x u e
    exact pay_nonneg _ (unit4_nn _ _ _)
  · intro b x u e
    unfold four
    rw [flat_rev _ _ _ b x u]
  · rintro b x u ⟨q,z⟩ hp
    have hf : small G A q ∧ flat G A q b x u z := by
      by_contra hn
      exact hp (pay_no hn _)
    obtain ⟨hs,hb,hx,hu,hz,hbx,hbu,hbz,hxu,hxz,huz⟩ := hf
    exact row_valid ⟨hbx.1,hs.1,hb,hx⟩ ⟨hbu.1,hs.1,hb,hu⟩ ⟨hz,hxu.1,hbz.1,hxz.1,huz.1⟩

lemma four_share (G : SimpleGraph X) (ha : 2 ≤ A) (p q : X × X) :
    A * bucket (four G A) p q ≤ pay (joined G p q) (low G A p) := by
  have hp : 0 < A := by linarith
  have hl : 0 ≤ low G A p := pay_nonneg _ (by positivity)
  by_cases he : small G A q ∧ joined G p q ∧ r G p ≤ A
  · rw [pay_yes he.2.1,low,pay_yes he.2.2]
    have hr : 0 < r G q := by linarith only [he.1.2.1]
    let c := fun u => Stability.common G u q
    have ht : bucket (four G A) p q ≤
        ∑ u, ∑ z, pay (c u ∧ c z) (unit4 G A q) := by
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro z _
      exact pay_mono (fun h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩) (unit4_nn _ _ _)
    apply (mul_le_mul_of_nonneg_left ht hp.le).trans
    have hh := num_sum (fun s : X × X => c s.1 ∧ c s.2) (unit4 G A q)
    rw [Fintype.sum_prod_type,num_prod] at hh
    rw [hh]
    change A*(r G q * r G q * (A^2 * (r G q)^2)⁻¹) ≤ A⁻¹
    exact le_of_eq (by field_simp)
  · have hz : bucket (four G A) p q = 0 := by
      apply sum_eq_zero
      intro u _
      apply sum_eq_zero
      intro z _
      apply pay_no
      rintro ⟨hs,hb,hx,_,_,hbx,_⟩
      exact he ⟨hs,⟨hbx.1,hs.1,hb,hx⟩,hbx.2⟩
    rw [hz,mul_zero]
    exact pay_nonneg _ hl

lemma four_shares (G : SimpleGraph X) (ha : 2 ≤ A) :
    Shares G (four G A) (low G A) A := by
  have h := low_coeff G ha (show (8:ℝ) ≤ 8 from le_rfl)
  exact ⟨four_sound G A,h.pos,h.nn,h.linear,h.square,four_share G ha⟩

lemma four_hit_first (G : SimpleGraph X) (A : ℝ) (a x : X) :
    (∑ b, part (four G A) b x (fun u _ => a = u)) = mass (four G A) a x := by
  unfold part
  rw [sum_comm]
  simp_rw [← pay_sum,pay_choose]
  unfold mass
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro p _
  unfold four
  rw [flat_first _ _ _ b x a]

lemma four_hit_last (G : SimpleGraph X) (A : ℝ) (a x : X) :
    (∑ b, part (four G A) b x (fun _ p => a = p.2)) = mass (four G A) a x := by
  unfold part mass
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  simp only [Fintype.sum_prod_type,pay_choose]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro b _
  unfold four
  rw [flat_last _ _ _ b x u a]

lemma Budget.four_bound (h : Budget G D b T A U Z) (ha : 2 ≤ A) : total (four G A) ≤ Z := by
  have hs := four_shares G ha
  apply h.total_bound hs
  right
  intro a x
  have hv := sum_le_sum (s := univ) fun y _ =>
    hs.part_union y x (fun u _ => a = u) (fun _ p => a = p.2)
  rw [sum_add_distrib,four_hit_first,four_hit_last] at hv
  unfold port
  linarith only [hv,hs.mass_le a x,h.lower]

end
end KWZ.Codegree
