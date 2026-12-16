module

public import Audit.ExtraBases

/-! Finite version of the implication from a light heavy-path mass to
a small number of failed triples. This already incorporates the colouring,
the paired walk and the ordered blocking-set contradiction. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Low
open Finset SimpleGraph Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W}
    {n K k q m D : ℕ} {hn : R0.Legal n} {r : ℝ}

def cap (D k K : ℕ) (r : ℝ) :=
  49*(D:ℝ)^3*((k:ℝ)^2)^2*r*((8:ℝ)^(K+7))^2

theorem frame_size (W : Type*) [Fintype W] :
    Fintype.card (Frame W) = Fintype.card W ^ 3 := by simp [Frame]

theorem frames (hn : R0.Legal n) (k : ℕ) (hmin : Core.minimum ((3*q:ℕ):ℝ) G) (hk : K+5 ≤ q) :
    let T := remainder (Glue.small hn) G K k q
    T.card*q^3 ≤ ∑ A : Frame W, (T.filter fun e => Blocked hn G K k A e).card := by
  intro T
  rw [← Count.exchange T univ (fun A e => Blocked hn G K k A e)]
  calc
    _ = ∑ _ ∈ T, q^3 := by simp
    _ ≤ _ := sum_le_sum fun _ he => base_count hmin hk he

theorem remainder_size (hn : R0.Legal n) (k : ℕ) (hmin : Core.minimum ((3*q:ℕ):ℝ) G)
    (hk : K+5 ≤ q) (hl : n+1=2*(m+1)) (hD : 1 ≤ D) (hr : 1 ≤ r)
    (deg : ∀ w, G.degree w ≤ D) (hw : Ready m (1/r) ((D:ℝ)^2)) :
    (((remainder (Glue.small hn) G K k q).card:ℝ)*(q:ℝ)^3)^2 ≤
      (Fintype.card W:ℝ)^6 * cap D k K r := by
  let T := remainder (Glue.small hn) G K k q
  let F := fun A : Frame W => ((T.filter fun e => Blocked hn G K k A e).card:ℝ)
  have h₁ : (T.card:ℝ)*(q:ℝ)^3 ≤ ∑ A, F A := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (frames hn k hmin hk)
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sum] using hh
  have h₂ : ∀ A, F A ^ 2 ≤ cap D k K r := fun A =>
    before_colour (T:=T.filter fun e => Blocked hn G K k A e)
      (fun _ he => (mem_filter.mp he).2) hl hD hr deg hw
  have h₃ : (∑ A, F A^2) ≤ Fintype.card (Frame W)*cap D k K r := by
    simpa using sum_le_card_nsmul univ (fun A => F A^2) _ (fun A _ => h₂ A)
  apply le_trans (pow_le_pow_left₀ (by positivity) h₁ 2)
  apply le_trans sq_sum_le_card_mul_sum_sq
  rw [card_univ]
  apply le_trans (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _))
  rw [frame_size,Nat.cast_pow]
  exact le_of_eq (by ring)

theorem estimate (hn : R0.Legal n) (k : ℕ) (hmin : Core.minimum ((3*q:ℕ):ℝ) G)
    (hk : K+5 ≤ q) (hl : n+1=2*(m+1)) (hD : 1 ≤ D) (hr : 1 ≤ r)
    (deg : ∀ w, G.degree w ≤ D) (hw : Ready m (1/r) ((D:ℝ)^2)) :
    ∃ (R P C : ℕ), Core.failures (Glue.small hn) G K ≤ R+9*(P*D)+3*(C*D^2) ∧
      P ≤ heavy G k + Fintype.card W*D ∧ C*q ≤ P ∧
      ((R:ℝ)*(q:ℝ)^3)^2 ≤ (Fintype.card W:ℝ)^6 * cap D k K r :=
  ⟨_,_,_,discards _ _ _ _ _ deg,path_le G k deg,crowded_count G k q,
    remainder_size hn k hmin hk hl hD hr deg hw⟩

end Turaudit.Low
