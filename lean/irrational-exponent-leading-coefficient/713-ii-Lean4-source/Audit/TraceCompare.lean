module

public import Audit.TraceReflect

/-! The interpolation estimate of §7.3 follows from reflection of
two finite walks. First compare even splits, then odd splits. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Reflect
open Finset Matrix
variable {V : Type*} [Fintype V] [DecidableEq V] {A C : Mat V}

theorem even_max (ha : Aᵀ=A) (hc : Cᵀ=C) (a n i : ℕ) (hi : i ≤ n) :
    pair A C (2*(a+i)) (2*(a+(n-i))) ≤ pair A C (2*a) (2*(a+n)) := by
  let f : ℕ → ℝ := fun j => pair A C (2*(a+j)) (2*(a+(n-j)))
  have h : ∀ j, j+2 ≤ n → 2*f (j+1) ≤ f j+f (j+2) := by
    intro j hj
    dsimp only [f]
    have hm := mid ha hc (a+j) (a+(n-j)) (a+(j+2)) (a+(n-(j+2)))
    rw [show a+j+(a+(j+2))=2*(a+(j+1)) from by omega,
        show a+(n-j)+(a+(n-(j+2)))=2*(a+(n-(j+1))) from by omega] at hm
    simpa only [two_mul] using hm
  have he : f n=f 0 := by simp only [f,tsub_self,tsub_zero,add_zero]; exact swap _ _
  simpa only [f,tsub_zero,add_zero] using end_max f n h he i hi

theorem compare (ha : Aᵀ=A) (hc : Cᵀ=C) (a n i j : ℕ)
    (hi : 2*a ≤ i) (hj : 2*a ≤ j) (he : i+j=4*a+2*n) :
    pair A C i j ≤ pair A C (2*a) (2*(a+n)) := by
  let k := (i-2*a)/2
  have hk : k ≤ n := by omega
  have hl := even_max ha hc a n k hk
  by_cases h : i=2*(a+k)
  · rw [h,show j=2*(a+(n-k)) from by omega]
    exact hl
  have hr := even_max ha hc a n (k+1) (by omega)
  have hm := mid ha hc (a+k) (a+(n-k)) (a+(k+1)) (a+(n-(k+1)))
  rw [show a+k+(a+(k+1))=i from by omega,
    show a+(n-k)+(a+(n-(k+1)))=j from by omega] at hm
  simp only [two_mul] at hl hr ⊢
  linarith

theorem edge_gap (ha : Aᵀ=A) (hc : Cᵀ=C) (n i j : ℕ) (h : i+j=2*n) :
    pair A C i j ≤ trace ((C*C)*A^(2*n)) := by
  simpa [pair] using compare ha hc 0 n i j (by omega) (by omega) (by omega)

theorem state_gap (ha : Aᵀ=A) (hc : Cᵀ=C) (n i j : ℕ)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (h : i+j=2*n+2) :
    pair A C i j ≤ trace ((C*A^2*C)*A^(2*n)) := by
  have hh := compare ha hc 1 (n-1) i j (by omega) (by omega) (by omega)
  rw [show (1:ℕ)+(n-1)=n from by omega,Nat.mul_one] at hh
  exact hh

end Turaudit.Reflect
