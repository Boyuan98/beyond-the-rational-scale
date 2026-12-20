module

public import Audit.QEDivision
public import Audit.QEVisible

/-! After a specialization retaining the leading coefficient, the pseudo-remainder tests both divisibility and vanishing at roots of the pivot. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.QE
open Finset Polynomial
open scoped Classical
variable {R : Type} [CommRing R] {f p q : R[X]}

def rem (hf : 0<f.natDegree) (p : R[X]) := (divide hf p).choose

theorem rem_lt (hf : 0<f.natDegree) (p : R[X]) : (rem hf p).natDegree<f.natDegree := by
  obtain ⟨_,_,h,_⟩ := (divide hf p).choose_spec
  exact h

variable (w : Env R) (hl : w.φ f.leadingCoeff≠0)
include hl

theorem remainder (hf : 0<f.natDegree) (p : R[X]) :
    ∃ (u h : w.K[X]), IsUnit u ∧
      u*p.map w.φ=(rem hf p).map w.φ+h*f.map w.φ ∧ ∀ x, u.eval x≠0 := by
  obtain ⟨i,h,_,he⟩ := (divide hf p).choose_spec
  have hm := congrArg (Polynomial.map w.φ) he
  rw [Polynomial.map_mul,Polynomial.map_pow,map_C,Polynomial.map_add,
    Polynomial.map_mul] at hm
  exact ⟨_,_,((isUnit_iff_ne_zero.mpr hl).map Polynomial.C).pow i,hm,
    fun _ => by rw [eval_pow,eval_C];exact pow_ne_zero _ hl⟩

theorem root_iff (hf : 0<f.natDegree) (p : R[X]) {x : w.K} (hx : (f.map w.φ).eval x=0) :
    ((p.map w.φ).eval x=0 ↔ ((rem hf p).map w.φ).eval x=0) := by
  obtain ⟨u,h,_,he,hu⟩ := remainder w hl hf p
  have hh := congrArg (fun q : w.K[X] => q.eval x) he
  simp only [eval_mul,eval_add,hx,mul_zero,add_zero] at hh
  rw [←hh,mul_eq_zero,or_iff_right (hu x)]

theorem dvd_iff (hf : 0<f.natDegree) (p : R[X]) :
    (f.map w.φ ∣ p.map w.φ ↔ (rem hf p).map w.φ=0) := by
  obtain ⟨u,h,hu,he,_⟩ := remainder w hl hf p
  have hh : f.map w.φ ∣ u*p.map w.φ ↔ f.map w.φ ∣ (rem hf p).map w.φ := by
    rw [he,dvd_add_left (dvd_mul_left _ _)]
  rw [hu.dvd_mul_left] at hh
  rw [hh]
  constructor
  · intro hd
    by_contra hn
    have hl' := natDegree_le_of_dvd hd hn
    rw [natDegree_map_of_leadingCoeff_ne_zero _ hl] at hl'
    exact (natDegree_map_le.trans_lt (rem_lt hf p)).not_ge hl'
  exact fun h₀ => by rw [h₀];exact dvd_zero _

end Turaudit.QE
