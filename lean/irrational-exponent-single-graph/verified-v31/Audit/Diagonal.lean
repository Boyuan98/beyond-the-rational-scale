module

public import Audit.Boundary
public import Audit.Blocks

/-! Uniformity in §§11.3 and 14.6. The predicate under the limit may
quantify over arbitrarily many sets and both sides at each index. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Boundary
open Filter Real Finset Topology
open scoped Classical

theorem slow (P : ℕ → ℝ → Prop)
    (hp : ∀ f, 0 < f → f < 1/3 → ∀ᶠ n in atTop, P n f) :
    ∃ ω : ℕ → ℝ, Tendsto ω atTop (𝓝 0) ∧ (∀ n, 0 < ω n) ∧
      ∀ᶠ n in atTop, P n (ω n) := by
  let a : ℕ → ℝ := fun i => (1 / ((i:ℝ)+1)) / 4
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 4
  have hap : ∀ i, 0 < a i := fun i => by unfold a; positivity
  have has : ∀ i, a i < 1/3 := by
    intro i
    unfold a
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) i]
  choose N hN using fun i => eventually_atTop.mp (hp (a i) (hap i) (has i))
  let idx := fun n => Nat.findGreatest (fun i => N i ≤ n) n
  have hidx : Tendsto idx atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (N m)] with n hn hNn
    exact Nat.le_findGreatest (P := fun i => N i ≤ n) hn hNn
  refine ⟨a ∘ idx,ha.comp hidx,fun n => hap _,?_⟩
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  exact hN (idx n) n (Nat.findGreatest_spec (P := fun i => N i ≤ n) (Nat.zero_le n) hn)

theorem slow_deletion (L : ℕ → ℝ → ℝ)
    (h : ∀ f, 0 < f → f < 1/3 → Tendsto (fun n => L n f) atTop (𝓝 0)) :
    ∃ ω : ℕ → ℝ, Tendsto ω atTop (𝓝 0) ∧ (∀ n, 0 < ω n) ∧
       Tendsto (fun n => L n (ω n)) atTop (𝓝 0) := by
  obtain ⟨ω,hw,hpos,he⟩ := slow (fun n f => |L n f| < f) (by
    intro f hf hf'
    have ht := (h f hf hf').abs
    rw [abs_zero] at ht
    exact (tendsto_order.mp ht).2 _ hf)
  refine ⟨ω,hw,hpos,?_⟩
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [he,(tendsto_order.mp hw).2 (-b) (by linarith)] with n hn h1
    linarith [(abs_lt.mp hn).1]
  · intro b hb
    filter_upwards [he,(tendsto_order.mp hw).2 b hb] with n hn h1
    exact (abs_lt.mp hn).2.trans h1

/-- An indexed version of precisely the moment input needed in §14.6.
Quantifiers over j are INSIDE the eventual bound and hence share the saving. -/
def MomentInput {J : ℕ → Type*} (N : ℕ → ℝ)
    (size mass : ∀ n, J n → ℝ) : Prop :=
  ∀ ω : ℕ → ℝ, Tendsto ω atTop (𝓝 0) →
    ∃ z : ℝ, 0 < z ∧ ∀ᶠ n : ℕ in atTop, ∀ j : J n,
      size n j ≤ N n ^ (2/3+ω n) → mass n j ≤ N n ^ (2-z)

theorem uniform {J : ℕ → Type*} {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {size mass qmass : ∀ n, J n → ℝ} (hm : MomentInput N size mass)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j : J n, size n j ≤ N n ^ (2/3+ε))
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j : J n,
      qmass n j ≤ (N n^ε)^2 * mass n j) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1/3 ∧
      ∀ᶠ n : ℕ in atTop, ∀ j : J n, qmass n j ≤ N n^(2-ζ) := by
  obtain ⟨ω,hω,_,he⟩ := slow (fun n f => ∀ j : J n, size n j ≤ N n^(2/3+f))
    (fun f hf _ => hs _ hf)
  obtain ⟨z,hz,hm'⟩ := hm ω hω
  refine ⟨min (z/2) (1/4),lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),?_⟩
  filter_upwards [he,hm',hw (z/4) (by linarith),hN.eventually (eventually_ge_atTop 1)]
    with n hn hmn hwn h1
  intro j
  have h0 : 0 < N n := by linarith
  calc
    _ ≤ (N n^(z/4))^2 * mass n j := hwn j
    _ ≤ (N n^(z/4))^2 * N n^(2-z) :=
      mul_le_mul_of_nonneg_left (hmn j (hn j)) (sq_nonneg _)
    _ ≤ _ := by
      rw [sq,← rpow_add h0,← rpow_add h0]
      exact rpow_le_rpow_of_exponent_le h1 (by linarith [min_le_left (z/2) (1/4)])

end Turaudit.Boundary
