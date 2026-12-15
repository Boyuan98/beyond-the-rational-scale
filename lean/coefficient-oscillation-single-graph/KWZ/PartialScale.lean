import KWZ.PartialAffine

/-! # Relative-error form of the finite partial-operation stability estimates -/
namespace KWZ.Stability.PartialTable
open Finset
noncomputable section
universe w
variable {X : Type w} [Fintype X] {op : Table X} {L n t : ℕ}

/-- A failed composition includes every hole at an inner input. -/
lemma holes_of_assoc (hn : 192*t < Fintype.card X) (ha : err (Assoc op) ≤ t^3) :
    err (Defined op) ≤ t^2 := by
  have h : err (fun p : (X × X) × X => Defined op p.1) ≤ err (Assoc op) := by
    apply err_mono
    rintro p ⟨u,_,_,hu,_⟩
    exact ⟨u,hu⟩
  rw [err_fst] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card X by omega)
  apply (h.trans ha).trans
  rw [pow_succ]
  exact Nat.mul_le_mul_left _ (by omega)

lemma choose_error {e : ℕ} (hn : 0 < n) (hl : 0 < L) (ha : (400*L)^3*e ≤ n^3) :
    ∃ t : ℕ, 192*t < n ∧ 200*L*t ≤ n ∧ e ≤ t^3 := by
  let t := n/(200*L)
  have ht : 200*L*t ≤ n := Nat.mul_div_le _ _
  have hb : 200*t ≤ n := by
    linarith only [ht,Nat.mul_le_mul_right t (show 1 ≤ L from hl)]
  refine ⟨t,by omega,ht,?_⟩
  by_cases hm : n < 200*L
  · by_contra! he
    have h₁ : 1 ≤ e := by omega
    have h₂ := (Nat.mul_le_mul_left ((400*L)^3) h₁).trans ha
    rw [mul_one] at h₂
    exact not_lt_of_ge h₂ (Nat.pow_lt_pow_left (by omega) (by decide))
  have hp : 0 < 200*L := by positivity
  have h₁ : 200*L ≤ 200*L*t := Nat.le_mul_of_pos_right _ (Nat.div_pos (by omega) hp)
  have h₂ := Nat.mod_add_div n (200*L)
  have h₃ := Nat.mod_lt n hp
  have h₄ : n ≤ 400*L*t := by
    change n%(200*L) + 200*L*t = n at h₂
    linarith only [h₁,h₂,h₃]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (400*L)^3 by positivity)
  rw [← mul_pow]
  exact ha.trans (Nat.pow_le_pow_left h₄ _)

lemma size_at_scale {k : ℕ} (hn : 0 < n) (ht : 200*L*t ≤ n)
    (hs : n ≤ k + 3*t) (hu : k*n ≤ n*n+k*(6*t)) :
    L*n ≤ L*k+n ∧ L*k ≤ L*n+n := by
  constructor
  · linarith only [Nat.mul_le_mul_left L hs,ht,Nat.zero_le (L*t)]
  · by_contra! h
    have h₂ : k ≤ 2*n := by
      apply Nat.le_of_mul_le_mul_right _ hn
      have h₃ : 12*t ≤ n := by
        by_cases h₀ : L = 0
        · simp [h₀] at h
        linarith only [ht,Nat.mul_le_mul_right t (show 1 ≤ L by omega),Nat.zero_le t]
      linarith only [hu,Nat.mul_le_mul_left k h₃]
    linarith only [Nat.mul_le_mul_left L hu, Nat.mul_le_mul_left k ht, Nat.mul_le_mul_right n h₂,
      Nat.mul_lt_mul_of_pos_right h hn,Nat.zero_le (k*L*t),Nat.zero_le (n*n)]

lemma small_ratio {b : ℕ} (hl : 0 < L) (ht : 200*L*t ≤ n)
    (hb : b ≤ 72*t*n + 9*t^2) : L*b ≤ n^2 := by
  have hv : t ≤ n := by linarith only [ht,Nat.mul_le_mul_right t (show 1 ≤ L by omega),Nat.zero_le t]
  have hx : t^2 ≤ t*n := by rw [sq]; exact Nat.mul_le_mul_left t hv
  linarith only [Nat.mul_le_mul_left L hb,Nat.mul_le_mul_left L hx,
    Nat.mul_le_mul_right n ht,Nat.zero_le (L*t*n)]

/-- The reciprocal accuracy L is arbitrary. No separate density or large-order hypothesis. -/
theorem group_at_scale (hi : RowInjective op) (hs : ∀ a b, op a b = op b a)
    (hn : 0 < Fintype.card X) (hl : 0 < L)
    (ha : (400*L)^3 * err (Assoc op) ≤ (Fintype.card X)^3) :
    ∃ (K : Type w) (_ : AddCommGroup K) (_ : Finite K) (U : X → Prop) (φ : X → K),
      Set.InjOn φ {x | U x} ∧ L * err U ≤ Fintype.card X ∧
      L * Fintype.card X ≤ L * Nat.card K + Fintype.card X ∧
      L * Nat.card K ≤ L * Fintype.card X + Fintype.card X ∧
      L * err (AddLaw op U φ) ≤ (Fintype.card X)^2 := by
  obtain ⟨t,hs',ht,he⟩ := choose_error hn hl ha
  obtain ⟨K,g,f,U,φ,hu,hinj,hk,hm,hadd⟩ := partial_recovery hi hs hs' (holes_of_assoc hs' he) he
  obtain ⟨hm₁,hm₂⟩ := size_at_scale hn ht hk hm
  refine ⟨K,g,f,U,φ,hinj,?_,hm₁,hm₂,small_ratio hl ht ?_⟩
  · linarith only [Nat.mul_le_mul_left L hu,ht,Nat.zero_le (L*t)]
  · linarith only [hadd,Nat.zero_le (t*Fintype.card X),Nat.zero_le (t^2)]

theorem affine_at_scale (hturn : Turn op) (hs : ∀ a b, op a b = op b a) (e : X)
    (hl : 0 < L) (ha : (400*L)^3 * err (Assoc (shift op e)) ≤ (Fintype.card X)^3) :
    ∃ (K : Type w) (_ : AddCommGroup K) (_ : Finite K) (U : X → Prop) (φ : X → K) (h : K),
      Set.InjOn φ {x | U x} ∧ L * err U ≤ Fintype.card X ∧
      L * Fintype.card X ≤ L * Nat.card K + Fintype.card X ∧
      L * Nat.card K ≤ L * Fintype.card X + Fintype.card X ∧
      L * err (AddLaw (shift op e) U φ) ≤ (Fintype.card X)^2 ∧
      L * err (AffineLaw op U φ h) ≤ (Fintype.card X)^2 := by
  have hn := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨e⟩)
  obtain ⟨t,hs',ht,he⟩ := choose_error hn hl ha
  obtain ⟨K,g,f,U,φ,h,hu,hinj,hk,hm,hadd,haff⟩ :=
    partial_affine_recovery hturn hs e hs' (holes_of_assoc hs' he) he
  obtain ⟨hm₁,hm₂⟩ := size_at_scale hn ht hk hm
  refine ⟨K,g,f,U,φ,h,hinj,?_,hm₁,hm₂,small_ratio hl ht ?_,small_ratio hl ht haff⟩
  · linarith only [Nat.mul_le_mul_left L hu,ht,Nat.zero_le (L*t)]
  · linarith only [hadd,Nat.zero_le (t*Fintype.card X),Nat.zero_le (t^2)]

end
end KWZ.Stability.PartialTable
