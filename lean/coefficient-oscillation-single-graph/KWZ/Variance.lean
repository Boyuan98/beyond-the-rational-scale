import KWZ.Count
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! A natural-number form of the degree concentration used in §4. -/
namespace KWZ.Stability
open Finset

abbrev precision : ℕ := 100000000000000

def typical (n d : ℕ) : Prop := 29*n ≤ 10*d^2 ∧ 10*d^2 ≤ 31*n
instance (n d : ℕ) : Decidable (typical n d) := by unfold typical; infer_instance

def outMass (n d : ℕ) : ℕ := if typical n d then 0 else d^2

private lemma square_twice (x y : ℕ) : 2*x*y ≤ x^2+y^2 := by
  rcases le_total x y with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith only [Nat.zero_le (d^2)]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith only [Nat.zero_le (d^2)]

private lemma square_charge {x m : ℕ} (h : 101*x ≤ 100*m ∨ 100*m ≤ 99*x) :
    x^2 + 20000*x*m ≤ 10000*(x^2+m^2) := by
  rcases h with h|h
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
    have hs : (100*m)^2 = (101*x + z)^2 := congrArg (fun a => a^2) hz
    have ht : (100*m)*x = (101*x + z)*x := congrArg (fun a => a*x) hz
    nlinarith only [hs,ht,Nat.zero_le (x*z),Nat.zero_le (z^2)]
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
    have hs : (99*x)^2 = (100*m+z)^2 := congrArg (fun a => a^2) hz
    have ht : (99*x)*z = (100*m+z)*z := congrArg (fun a => a*z) hz
    have hu : (99*x)*x = (100*m+z)*x := congrArg (fun a => a*x) hz
    nlinarith only [hs,ht,hu,Nat.zero_le (x*z),Nat.zero_le (z^2)]

lemma outMass_charge (n d m : ℕ) (hl : 299*n^3 ≤ 100*m^2) (hu : 100*m^2 ≤ 301*n^3) :
    n^2*outMass n d + 20000*(n*d)*m ≤ 10000*((n*d)^2 + m^2) := by
  rw [outMass]
  split
  · nlinarith only [square_twice (n*d) m]
  · rename_i h
    rw [← mul_pow]
    apply square_charge
    unfold typical at h
    by_cases hb : 29*n ≤ 10*d^2
    · right
      have hd : 31*n < 10*d^2 := lt_of_not_ge (fun hh => h ⟨hb,hh⟩)
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      nlinarith only [hu,Nat.mul_le_mul_left (n^2) hd.le,Nat.zero_le (n^3)]
    · left
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      nlinarith only [hl,Nat.mul_le_mul_left (n^2) (lt_of_not_ge hb).le,Nat.zero_le (n^3)]

variable {X : Type*} [Fintype X]

def mass (d : X → ℕ) := ∑ x, d x ^ 2
def total (d : X → ℕ) := ∑ x, d x

structure NearDegree (d : X → ℕ) : Prop where
  lower : (3*precision-1)*(Fintype.card X)^3 ≤ precision*(total d)^2
  upper : precision*mass d ≤ (3*precision+1)*(Fintype.card X)^2

lemma total_sq_le (d : X → ℕ) : (total d)^2 ≤ Fintype.card X * mass d := by
  have h := sum_mul_sq_le_sq_mul_sq (R := ℕ) (univ : Finset X) (fun _ => 1) d
  simpa only [one_mul,one_pow,sum_const,card_univ,smul_eq_mul,mul_one,mass,total] using h

lemma sum_charge (d : X → ℕ) (n m : ℕ) (hn : Fintype.card X = n) (hm : total d = m)
    (hl : 299*n^3 ≤ 100*m^2) (hu : 100*m^2 ≤ 301*n^3) :
    n^2*(∑ x, outMass n (d x)) + 10000*n*m^2 ≤ 10000*n^2*mass d := by
  have h := sum_le_sum (s := univ) (fun x _ => outMass_charge n (d x) m hl hu)
  have he : (∑ x,20000*(n*d x)*m) = 20000*n*m^2 := by
    simp_rw [← mul_assoc]
    rw [← sum_mul,← mul_sum, show (∑ x,d x) = m from hm]
    ring
  rw [sum_add_distrib,← mul_sum,he,← mul_sum,sum_add_distrib,sum_const,
      card_univ,hn,smul_eq_mul] at h
  simp only [mul_pow,← mul_sum] at h
  unfold mass
  nlinarith only [h]

lemma NearDegree.outside {d : X → ℕ} (hd : NearDegree d) (hn : 0 < Fintype.card X) :
    precision*(∑ x, outMass (Fintype.card X) (d x)) ≤ 20000*(Fintype.card X)^2 := by
  let n := Fintype.card X
  let m := total d
  have h₁ : (3*precision-1)*n^3 ≤ precision*m^2 := hd.lower
  have h₂ : precision*mass d ≤ (3*precision+1)*n^2 := hd.upper
  have h₃ : m^2 ≤ n*mass d := total_sq_le d
  have hl : 299*n^3 ≤ 100*m^2 := by
    norm_num [precision] at h₁
    linarith only [h₁,Nat.zero_le (n^3)]
  have hu : 100*m^2 ≤ 301*n^3 := by
    have h := Nat.mul_le_mul_left n h₂
    norm_num [precision] at h
    nlinarith only [h,h₃,Nat.zero_le (n^3)]
  have h := sum_charge d n m rfl rfl hl hu
  have a := Nat.mul_le_mul_left precision h
  have b := Nat.mul_le_mul_left (10000*n) h₁
  have c := Nat.mul_le_mul_left (10000*n^2) h₂
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 2) hn)
  change n^2 * (precision * (∑ x, outMass n (d x))) ≤ n^2 * (20000*n^2)
  norm_num [precision] at a b c ⊢
  nlinarith only [a,b,c]

end KWZ.Stability
