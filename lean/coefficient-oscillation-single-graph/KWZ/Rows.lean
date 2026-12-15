import KWZ.Count

/-!
# A finite stability lemma for rows that are permutations
A row P approximately composes with row x to give the row indexed by P x.
It also approximately commutes with most rows. Both defects are measured
in the unnormalized Hamming metric. No result about approximate groups
is used.
-/

namespace KWZ.Stability
open Equiv Finset

variable {X : Type*} [Fintype X] {A : X → Perm X} {t u : ℕ} {P Q : Perm X}

structure Good (A : X → Perm X) (P : Perm X) (t : ℕ) : Prop where
  act : err (fun x => ham (P * A x) (A (P x)) ≤ t) ≤ t
  comm : err (fun x => ham (P * A x) (A x * P) ≤ t) ≤ t

lemma Good.one (A : X → Perm X) (t : ℕ) : Good A 1 t := by
  constructor <;> simp [err,cost]

lemma Good.mono (hp : Good A P t) (h : t ≤ u) : Good A P u :=
  ⟨le_trans (err_mono (fun _ hx => le_trans hx h)) (hp.act.trans h),
    le_trans (err_mono (fun _ hx => le_trans hx h)) (hp.comm.trans h)⟩

lemma Good.mul (hp : Good A P t) (hq : Good A Q u) : Good A (P*Q) (t+u) := by
  constructor
  · have hm := err_and (fun x => ham (P * A (Q x)) (A (P (Q x))) ≤ t)
      (fun x => ham (Q * A x) (A (Q x)) ≤ u)
    have he := err_equiv Q (fun y => ham (P * A y) (A (P y)) ≤ t)
    rw [he] at hm
    refine le_trans (err_mono ?_) (hm.trans (Nat.add_le_add hp.act hq.act))
    rintro x ⟨hx,hy⟩
    rw [Perm.mul_apply, mul_assoc]
    have hb := ham_tri (P * (Q * A x)) (P * A (Q x)) (A (P (Q x)))
    rw [ham_left] at hb
    omega
  · have hm := err_and (fun x => ham (P * A x) (A x * P) ≤ t)
      (fun x => ham (Q * A x) (A x * Q) ≤ u)
    refine le_trans (err_mono ?_) (hm.trans (Nat.add_le_add hp.comm hq.comm))
    rintro x ⟨hx,hy⟩
    have hb := ham_tri (P * (Q * A x)) (P * (A x * Q)) ((A x * P) * Q)
    rw [ham_left,← mul_assoc P (A x) Q,ham_right] at hb
    rw [mul_assoc, ← mul_assoc (A x)]
    omega

lemma Good.inv (hp : Good A P t) : Good A P⁻¹ t := by
  constructor
  · rw [← err_equiv P]
    refine le_trans (err_mono ?_) hp.act
    intro x hx
    rw [Perm.inv_apply_self, ← ham_left P, ← mul_assoc, mul_inv_cancel, one_mul, ham_symm]
    exact hx
  · refine le_trans (err_mono ?_) hp.comm
    intro x hx
    rw [← ham_left P, ← ham_right P, ← mul_assoc P P⁻¹, mul_inv_cancel, one_mul,
        ← mul_assoc P (A x), mul_assoc (P * A x), inv_mul_cancel, mul_one, ham_symm]
    exact hx

lemma Good.close (hp : Good A P t) (hq : Good A Q u)
    (h : ham P Q + t + u < Fintype.card X) : ham P Q ≤ t+u := by
  let p := fun x => ham (P * A x) (A (P x)) ≤ t
  let q := fun x => ham (Q * A x) (A (Q x)) ≤ u
  have h0 : err (fun x => P x = Q x ∧ p x ∧ q x) < Fintype.card X := by
    apply lt_of_le_of_lt (err_and _ _)
    have e := err_and p q
    have ep : err p ≤ t := hp.act
    have eq : err q ≤ u := hq.act
    unfold ham at h
    omega
  obtain ⟨x,hx,hp',hq'⟩ := err_some h0
  unfold p at hp'
  unfold q at hq'
  rw [← hx] at hq'
  have hc := ham_tri (P*A x) (A (P x)) (Q*A x)
  rw [ham_right,ham_symm (A (P x))] at hc
  exact hc.trans (Nat.add_le_add hp' hq')

lemma Good.almost_commute (hp : Good A P t) (hq : Good A Q u)
    (h : u+t+t < Fintype.card X) : ham (P*Q) (Q*P) ≤ 2*(t+u) := by
  let p := fun x => ham (P*A x) (A x*P) ≤ t
  let q := fun x => ham (Q*A x) (A (Q x)) ≤ u
  have h0 : err (fun x => q x ∧ p x ∧ p (Q x)) < Fintype.card X := by
    apply lt_of_le_of_lt (err_and _ _)
    have e := err_and p (fun x => p (Q x))
    rw [err_equiv Q p] at e
    have hp' : err p ≤ t := hp.comm
    have hq' : err q ≤ u := hq.act
    omega
  obtain ⟨x,hx,h1,h2⟩ := err_some h0
  unfold q at hx
  unfold p at h1 h2
  rw [← ham_right (A x), mul_assoc, mul_assoc Q]
  calc
    _ ≤ ham (P * (Q * A x)) (P * A (Q x)) +
        ham (P * A (Q x)) (Q * (P * A x)) := ham_tri _ _ _
    _ ≤ u + (t + (u + t)) := by
      rw [ham_left]
      refine Nat.add_le_add hx ((ham_tri _ (A (Q x) * P) _).trans (Nat.add_le_add h2 ?_))
      apply le_trans (ham_tri _ ((Q * A x) * P) _)
      rw [ham_right, mul_assoc, ham_left, ham_symm (A (Q x)), ham_symm (A x * P)]
      exact Nat.add_le_add hx h1
    _ = _ := by omega

/-- All bounds are number-of-points bounds, not probabilities. -/
structure Rows (A : X → Perm X) (t : ℕ) (U : X → Prop) : Prop where
  small : 64 * t < Fintype.card X
  many : err U ≤ t
  good : ∀ x, U x → Good A (A x) t
  separated : ∀ a b, U a → U b → ham (A a) (A b) ≤ 4*t → a = b

variable {U : X → Prop}

lemma Rows.rounding (r : Rows A t U) (hp : Good A P (4*t)) :
    ∃ Q, Good A Q (2*t) ∧ ham Q P ≤ 4*t := by
  let p := fun x => ham (P * A x) (A (P x)) ≤ 4*t
  have h0 : err (fun x => p x ∧ U x ∧ U (P x)) < Fintype.card X := by
    apply lt_of_le_of_lt (err_and _ _)
    have h1 := err_and U (fun x => U (P x))
    rw [err_equiv P U] at h1
    have hp' : err p ≤ 4*t := hp.act
    have h2 := r.many
    have h3 := r.small
    omega
  obtain ⟨x,hx,ha,hb⟩ := err_some h0
  refine ⟨A (P x) * (A x)⁻¹, ?_, ?_⟩
  · exact ((r.good _ hb).mul (r.good _ ha).inv).mono (by omega)
  · rw [← ham_right (A x), inv_mul_cancel_right, ham_symm]
    exact hx

end KWZ.Stability
