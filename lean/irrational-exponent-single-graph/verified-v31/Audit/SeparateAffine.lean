module

public import Audit.SeparateForms

/-! The affine chart for a whole array. On this chart equality is tested by the homogeneous minors. This remains true after a cyclic shift. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Separation
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n d N : ℕ} {R S K F : Type} [CommRing R] [CommRing S] [Field K] [Field F] [Algebra F K]

def Open (x : Columns k R) := ∀ j, x j 2≠0

def read (x : Columns k K) : Level.Blocks k K :=
  fun j => (x j 0/x j 2,x j 1/x j 2)

def Accept (a : Param k n → K) (b : Pair k K) (z : Input k K) (e : Bool) :=
  Open (out b z e) ∧ energy a (read (out b z e))=target b e

theorem parallel_of_eq {x y : Columns k K} (hx : Open x) (hy : Open y) (he : read x=read y) :
    Parallel x y := by
  intro j r s
  have ht (i : Fin 3) : x j i*y j 2=y j i*x j 2 := by
    fin_cases i
    · exact (div_eq_div_iff (hx j) (hy j)).mp (congrArg Prod.fst (congrFun he j))
    · exact (div_eq_div_iff (hx j) (hy j)).mp (congrArg Prod.snd (congrFun he j))
    exact mul_comm _ _
  apply mul_right_cancel₀ (hy j)
  unfold minor
  linear_combination y j s * ht r - y j r * ht s

theorem eq_of_parallel {x y : Columns k K} (hx : Open x) (hy : Open y) (he : Parallel x y) :
    read x=read y := by
  funext j
  have ht (i : Fin 3) : x j i/x j 2=y j i/y j 2 := by
    apply (div_eq_div_iff (hx j) (hy j)).mpr
    rw [mul_comm (y j i)]
    exact sub_eq_zero.mp (he j i 2)
  exact Prod.ext (ht 0) (ht 1)

theorem inject {b : Pair k K} (h : InputFree b) {e : Bool} {z w : Input k K}
    (hz : Open (out b z e)) (hw : Open (out b w e))
    (he : read (out b z e)=read (out b w e)) : z=w :=
  h e _ _ (parallel_of_eq hz hw he)

def Collision [NeZero k] (b : Pair k R) (z : Input k R) :=
  ∃ t, Parallel (offset (out b z false) t) (out b z true)

theorem collision_iff [NeZero k] {b : Pair k K} {z : Input k K}
    (hz : ∀ e, Open (out b z e)) :
    Collision b z ↔ Meets (read (out b z false)) (read (out b z true)) := by
  apply exists_congr
  intro t
  rw [tuple_shift]
  have h : Open (offset (out b z false) t) := fun i => hz false (t+i)
  exact ⟨eq_of_parallel h (hz true),parallel_of_eq h (hz true)⟩

end Turaudit.Separation
