module

public import Audit.SmallVary

/-! Only the chosen arm is resampled. Hence the other arm itself can prescribe a forbidden value, including its own witness. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
variable {Y : Type*} {x : E → Y}

theorem Vary.limits (h : Vary S p b k x H) (sh : Shape L D)
    (hp : ∀ t ∈ S, p t ∈ FinCount.twins L Low.Step.z) (hH : 0<H) :
    Limit S (atSide p b) (witness p k) (S.card*D/H) ∧
    Limit S (atSide p b) (other p b k) (S.card*D/H) := by
  have aux (y : E → W) (g : W × W → W) :
      Given (success S (atSide p b) y g) x y := by
    intro e he t ht hx
    obtain ⟨he,h₁⟩ := mem_filter.mp he
    obtain ⟨ht,h₂⟩ := mem_filter.mp ht
    exact h₁.trans ((congrArg g (h.state _ he _ ht hx)).trans h₂.symm)
  exact ⟨fun g => h.rate sh hp (filter_subset _ _) hH (Or.inl (aux _ g)),
    fun g => h.rate sh hp (filter_subset _ _) hH (Or.inr (aux _ g))⟩

theorem Vary.collisions (h : Vary S p b false x H) (sh : Shape L D)
    (hp : ∀ t ∈ S, p t ∈ FinCount.twins L Low.Step.z) (hH : 0<H) :
    (collide S p Low.Step.w).card ≤ S.card*D/H ∧
    (collide S p (row (!b))).card ≤ S.card*D/H := by
  have aux (f : Single W → W) : Given (collide S p f) x (f ∘ arm p false) := by
    intro e he t ht hx
    obtain ⟨he,h₁⟩ := mem_filter.mp he
    obtain ⟨ht,h₂⟩ := mem_filter.mp ht
    exact h₁.trans ((congrArg f (h.opposite _ he _ ht hx)).trans h₂.symm)
  exact ⟨h.rate sh hp (filter_subset _ _) hH (Or.inl (aux _)),
    h.rate sh hp (filter_subset _ _) hH (Or.inr (aux _))⟩

theorem absorb {M R : ℕ} (h : M ≤ g*(R+M*D/H)) (hh : 0<H) (hg : 2*g*D ≤ H) :
    M ≤ 2*g*R := by
  have ht : 2*g*(M*D/H) ≤ M := by
    apply le_of_mul_le_mul_right _ hh
    rw [mul_assoc]
    apply (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans
    rw [show 2*g*(M*D)=M*(2*g*D) by ring]
    exact Nat.mul_le_mul_left _ hg
  linarith only [ht,h]

end Turaudit.Small
