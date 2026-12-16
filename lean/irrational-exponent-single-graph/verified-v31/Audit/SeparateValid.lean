module

public import Audit.SeparateForms

/-! Transparency of the two requirements on a pair of arrays. Neither invertibility nor inequivalence is attributed to an arbitrary specialization. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Separation
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n d N : ℕ} {R S K F : Type} [CommRing R] [CommRing S] [Field K] [Field F] [Algebra F K]

theorem parallel_visible (x y : Columns k R) :
    QE.Visible fun w : QE.Env R => Parallel (send w.φ x) (send w.φ y) := by
  apply (QE.all fun j => QE.all fun r => QE.all fun s => QE.atom (minor x y j r s)).iff
  intro w
  simp only [Parallel,minor_map]

theorem free_visible (b : Pair k R) :
    QE.Visible fun w : QE.Env R => InputFree (w.φ ∘ b) := by
  let P := fun (e : Bool) =>
    (fun _ _ _ g (z : Bool × Coord k → _) =>
      Parallel (out (g ∘ b) (fun i => z (false,i)) e)
        (out (g ∘ b) (fun i => z (true,i)) e) → ∀ i, z (false,i)=z (true,i) :
      QE.Family R (Bool × Coord k))
  have hp (e : Bool) : QE.Definable (P e) := by
    intro S _ g z
    have ht := parallel_visible (out (g ∘ b) (fun i => z (false,i)) e)
      (out (g ∘ b) (fun i => z (true,i)) e)
    have he := QE.all fun i => QE.atom (z (false,i)-z (true,i))
    apply (ht.not.or he).iff
    intro w
    rw [or_iff_not_imp_left,not_not,out_map,out_map]
    simp only [P,map_sub,sub_eq_zero]
    exact Iff.rfl
  apply (QE.all fun e => (hp e).every).iff
  intro w
  constructor
  · intro h e z z' ht
    exact funext (h e (fun i => if i.1 then z' i.2 else z i.2) ht)
  intro h e z ht
  exact congrFun (h e (fun i => z (false,i)) (fun i => z (true,i)) ht)

theorem valid_visible [NeZero k] (b : Pair k R) :
    QE.Visible fun w : QE.Env R => Valid (w.φ ∘ b) := by
  let P (t : Fin k) : QE.Family R (Coord k) := fun _ _ _ g z =>
    ¬Parallel (offset (out (g ∘ b) z false) t) (out (g ∘ b) z true)
  have hp (t : Fin k) : QE.Definable (P t) := by
    intro S _ g z
    apply (parallel_visible (offset (out (g ∘ b) z false) t) (out (g ∘ b) z true)).not.iff
    intro w
    rw [offset_map,out_map,out_map]
    exact Iff.rfl
  exact (free_visible b).and (QE.all fun t => (hp t).some)

end Turaudit.Separation
