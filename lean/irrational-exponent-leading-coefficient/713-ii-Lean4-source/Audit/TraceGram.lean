module

public import Audit.TraceSchur
public import Audit.TraceMoment
public import Audit.TraceCompare

/-! Both kinds of collisions use the same Gram estimate, with R_i=B_i
for edge labels and R_i=P_i A for state labels. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Reflect
open Finset Matrix
variable {V L : Type*} [Fintype V] [Fintype L] (R : L → Mat V)
    {u : V → ℝ} {s ρ : ℝ}

def gram := ∑ i, R i*(R i)ᵀ

theorem gram_nonneg (hn : ∀ i, Nonneg (R i)) : Nonneg (gram R) := by
  intro x y
  unfold gram
  rw [Matrix.sum_apply]
  apply sum_nonneg
  intro i _
  rw [Matrix.mul_apply]
  exact sum_nonneg fun j _ => mul_nonneg (hn i x j) (hn i y j)

theorem gram_symm : (gram R)ᵀ=gram R := by
  simp only [gram,Matrix.transpose_sum,transpose_mul,transpose_transpose]

theorem gram_bound (hn : ∀ i, Nonneg (R i)) (hr : 0 ≤ ρ)
    (hs : ∀ x, ∑ i, (R i *ᵥ u) x ≤ s*u x)
    (hp : ∀ i x, ((R i)ᵀ *ᵥ u) x ≤ ρ*u x) (x : V) :
    (gram R *ᵥ u) x ≤ s*ρ*u x := by
  unfold gram
  rw [Matrix.sum_mulVec,Finset.sum_apply]
  calc
    _ ≤ ∑ i, ρ * (R i *ᵥ u) x := by
      apply sum_le_sum
      intro i _
      rw [← mulVec_mulVec]
      change ∑ j, R i x j * ((R i)ᵀ *ᵥ u) j ≤ ρ * ∑ j, R i x j * u j
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro j _
      rw [mul_left_comm ρ]
      exact mul_le_mul_of_nonneg_left (hp i j) (hn i x j)
    _ ≤ _ := by
      rw [← Finset.mul_sum,mul_comm s,_root_.mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs x) hr

variable [DecidableEq V] {A : Mat V}

theorem gram_trace (ha : Aᵀ=A) (hu : ∀ x, 0 < u x) (hn : ∀ i, Nonneg (R i))
    (hr : 0 ≤ ρ) (hs : ∀ x, ∑ i, (R i *ᵥ u) x ≤ s*u x)
    (hp : ∀ i x, ((R i)ᵀ *ᵥ u) x ≤ ρ*u x) (n : ℕ) :
    (∑ i, trace (R i*(R i)ᵀ*A^(2*n))) ≤ s*ρ*moments A n := by
  have h := schur_power (gram_nonneg R hn) (gram_symm R) hu (gram_bound R hn hr hs hp) ha n
  unfold gram at h
  rw [Matrix.sum_mul,Matrix.trace_sum] at h
  exact h

theorem edge_collision (B : L → Mat V)
    (ha : Aᵀ=A) (hu : ∀ x, 0 < u x) (hn : ∀ i, Nonneg (B i))
    (hb : ∀ i, (B i)ᵀ=B i) (hr : 0 ≤ ρ)
    (hs : ∀ x, ∑ i, (B i *ᵥ u) x ≤ s*u x)
    (hp : ∀ i x, (B i *ᵥ u) x ≤ ρ*u x) (n j k : ℕ) (he : j+k=2*n) :
    (∑ i, pair A (B i) j k) ≤ s*ρ*moments A n := by
  apply le_trans _ (gram_trace B ha hu hn hr hs (fun i x => by rw [hb];exact hp i x) n)
  apply sum_le_sum
  intro i _
  rw [hb]
  exact edge_gap ha (hb i) n j k he

theorem state_collision (P : L → Mat V)
    (ha : Aᵀ=A) (hu : ∀ x, 0 < u x) (ha' : A *ᵥ u = u) (hna : Nonneg A)
    (hn : ∀ i, Nonneg (P i)) (hb : ∀ i, (P i)ᵀ=P i) (hr : 0 ≤ ρ)
    (hs : ∀ x, ∑ i, (P i *ᵥ u) x ≤ s*u x)
    (hp : ∀ i x, (A *ᵥ P i *ᵥ u) x ≤ ρ*u x) (n j k : ℕ)
    (hj : 2 ≤ j) (hk : 2 ≤ k) (he : j+k=2*n+2) :
    (∑ i, pair A (P i) j k) ≤ s*ρ*moments A n := by
  let F : L → Mat V := fun i => P i*A
  have hn' : ∀ i, Nonneg (F i) := by
    intro i x y
    unfold F
    rw [Matrix.mul_apply]
    exact sum_nonneg fun j _ => mul_nonneg (hn i x j) (hna j y)
  have hs' : ∀ x, ∑ i, (F i *ᵥ u) x ≤ s*u x := by
    simp only [F,← mulVec_mulVec,ha']
    exact hs
  have hp' : ∀ i x, ((F i)ᵀ *ᵥ u) x ≤ ρ*u x := by
    intro i x
    rw [show (F i)ᵀ=A*P i from by simp only [F,transpose_mul,ha,hb],← mulVec_mulVec]
    exact hp i x
  apply le_trans _ (gram_trace F ha hu hn' hr hs' hp' n)
  apply sum_le_sum
  intro i _
  have h : F i*(F i)ᵀ=P i*A^2*P i := by
    simp only [F,transpose_mul,ha,hb,pow_two,Matrix.mul_assoc]
  rw [h]
  exact state_gap ha (hb i) n j k hj hk he

end Turaudit.Reflect
