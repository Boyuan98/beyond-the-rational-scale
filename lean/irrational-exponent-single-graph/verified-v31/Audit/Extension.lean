module

public import Audit.PellSplit

/-! Automatic congruences by choosing the degree of the smaller base field.
In particular, no coprimality of C and t_j is needed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Aux
open Nat Finset

theorem overlap {m n x : ℕ} (hm : x ≡ 1 [MOD m]) (hn : x ≡ 1 [MOD n]) :
    x^n ≡ 1 [MOD n*m] := by
  have hd := Nat.modEq_iff_dvd.mp hm.symm
  rw [Nat.cast_one] at hd
  have hh : (n:ℤ) ∣ ∑ i ∈ range n, (x:ℤ)^i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have he : (x:ZMod n) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff x 1 n).mpr hn
    simp [he]
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,← geom_sum_mul]
  exact mul_dvd_mul hh hd

theorem enlarge {x m a b : ℕ} (h : x^a ≡ 1 [MOD m]) (ha : a ∣ b) : x^b ≡ 1 [MOD m] := by
  obtain ⟨l,rfl⟩ := ha
  rw [pow_mul]
  simpa using h.pow l

def HasDegree (m l g : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ l ∣ r ∧ r*l^g ≤ m ∧ ∀ p : ℕ, p.Coprime m → p^r ≡ 1 [MOD m]

theorem start {l : ℕ} (hl : 0 < l) : HasDegree (t (4*l)) l 0 := by
  have h0 : 0 < t (4*l) := (show 0 < 4*l by omega).trans_le (pell_growth _).2.1
  have hd : d (2*l) ∣ t (4*l) := by
    rw [show 4*l=2*(2*l) by ring,(doubling (2*l)).2]
    exact dvd_mul_left _ _
  have hfac := totient_factor (m:=2*l) (by omega) (even_two.mul_right _)
  have hlt := dvd_trans (dvd_mul_of_dvd_right (dvd_mul_left l 2) 2)
    (hfac.trans (totient_dvd_of_dvd hd))
  exact ⟨(t (4*l)).totient,totient_pos.mpr h0,hlt,by simpa using totient_le (t (4*l)),
    fun _ h => Nat.ModEq.pow_totient h⟩

theorem step {n l g : ℕ} (hn : 0 < n) (he : Even n) (hl : 0 < l) (hln : l ∣ n)
    (h : HasDegree (t n) l g) : HasDegree (t (2*n)) l (g+1) := by
  obtain ⟨r,hr,hlr,hbound,hpow⟩ := h
  have hd := (hln.trans (dvd_mul_left n 2)).trans (totient_factor hn he)
  have hd0 := Nat.totient_pos.mpr (show 0 < d n from (pell_growth n).1)
  let y := (d n).totient / l
  have hy : 0 < y := Nat.div_pos (Nat.le_of_dvd hd0 hd) hl
  have hy' : y*l = (d n).totient := Nat.div_mul_cancel hd
  rw [(doubling n).2]
  refine ⟨r*2*y,by positivity,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hlr _) _,?_,?_⟩
  · calc
      _ = 2*(r*l^g)*(y*l) := by rw [pow_succ];ring
      _ ≤ 2*t n*d n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hbound) (hy'.trans_le (Nat.totient_le _))
  · intro p hp
    obtain ⟨h2t,hpd⟩ := coprime_mul_iff_right.mp hp
    obtain ⟨hp2,hpt⟩ := coprime_mul_iff_right.mp h2t
    have he2 : p ≡ 1 [MOD 2] := by simpa using Nat.ModEq.pow_totient hp2
    have hp2' : p^r ≡ 1 [MOD 2] := by simpa using he2.pow r
    have hu := overlap (hpow p hpt) hp2'
    rw [← pow_mul] at hu
    have ht : (d n).totient ∣ r*2*y := by
      rw [← hy',mul_comm y]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left hlr 2) dvd_rfl
    exact (Nat.modEq_and_modEq_iff_modEq_mul (coprime_d n)).mp
      ⟨enlarge hu (dvd_mul_right _ _),enlarge (Nat.ModEq.pow_totient hpd) ht⟩

theorem iterate {l : ℕ} (hl : 0 < l) (a : ℕ) : HasDegree (t ((2^a*4)*l)) l a := by
  induction a with
  | zero => simpa using start hl
  | succ a ih =>
    rw [show 2^(a+1)*4*l = 2*(2^a*4*l) by rw [pow_succ];ring]
    exact step (by positivity) (Nat.even_mul.mpr (Or.inl (Nat.even_mul.mpr (Or.inr (by decide)))))
      hl (dvd_mul_left _ _) ih

/-- For j=32·l the automatic degree is smaller than the modulus
by at least a factor l³ / φ(C), with k fixed first. -/
theorem automatic_degree {l k : ℕ} (hl : 0 < l) (hk : 0 < k) :
    ∃ r : ℕ, 0 < r ∧ r*l^3 ≤ (C k).totient * period k (32*l) ∧
      ∀ p : ℕ, p.Coprime (period k (32*l)) → p^r ≡ 1 [MOD period k (32*l)] := by
  have h : HasDegree (t (32*l)) l 3 := iterate hl 3
  obtain ⟨r,hr,_,hb,he⟩ := h
  have hC := C_pos hk
  have ht := Nat.totient_pos.mpr hC
  refine ⟨(r*(C k).totient)*C k,by positivity,?_,?_⟩
  · unfold period
    calc
      _ = (C k).totient * (C k*(r*l^3)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
  · intro p hp
    unfold period at hp ⊢
    obtain ⟨hpC,hpt⟩ := Nat.coprime_mul_iff_right.mp hp
    rw [pow_mul p _ (C k)]
    exact overlap (enlarge (he p hpt) (dvd_mul_right _ _))
      (enlarge (Nat.ModEq.pow_totient hpC) (dvd_mul_left _ _))

end Turaudit.Aux
