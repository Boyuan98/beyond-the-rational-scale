module

public import Audit.FibrePolynomial

/-! Pinned-coordinate sections are definable with the system, line frame, common level and polynomial array as parameters. No upper bound on a fibre is presumed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Fibre
open Finset Freedom OrbitRows Slice
open scoped Classical
variable {k n b m : ℕ} {R K : Type} [CommRing R] [Field K]

abbrev Setup (k n : ℕ) := Param k n ⊕ Axis k ⊕ Fin 117
abbrev Inputs (k n b m : ℕ) := (Setup k n ⊕ Coef k b m) ⊕ Fin k

def setup (a : Param k n → R) (d : Frame k R) (t : Fin 117 → R) : Setup k n → R :=
  Sum.elim a (Sum.elim d t)

def works (q : Setup k n → K) (p : Coef k b m → K) :=
  Fits (q ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inr) p

def Box (P : (Fin k → R) → Prop) (J : Finset (Fin k)) (c x : Fin k → R) :=
  P x ∧ ∀ i∉J, x i=c i

def box (n b m : ℕ) (J : Finset (Fin k)) : QE.Relation (Inputs k n b m) (Fin k) :=
  fun _ _ _ v => Box (works (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr)) J (v ∘ Sum.inr)

theorem fits_visible (a : Param k n → R) (d : Frame k R) (t : Fin 117 → R)
    (p : Coef k b m → R) (u : Fin k → R) :
    QE.Visible (fun w : QE.Env R => Fits (w.φ ∘ a) (w.φ ∘ d) (w.φ ∘ t)
      (w.φ ∘ p) (w.φ ∘ u)) := by
  apply (QE.all fun i => Slice.visible a d t (run p u i)).iff
  intro w
  simp only [Fits,run_map]

theorem box_parametric (n b m : ℕ) (J : Finset (Fin k)) : QE.Parametric (box n b m J) := by
  intro R _ v x
  let q := v ∘ Sum.inl ∘ Sum.inl
  let p := v ∘ Sum.inl ∘ Sum.inr
  let c := v ∘ Sum.inr
  have ht := fits_visible (q ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inl) (q ∘ Sum.inr ∘ Sum.inr) p x
  have hp := QE.all fun i => (QE.fixed (i∈J)).or (QE.atom (x i-c i))
  apply (ht.and hp).iff
  intro w
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  rw [map_sub,sub_eq_zero,or_iff_not_imp_left]
  exact Iff.rfl

end Turaudit.Fibre
