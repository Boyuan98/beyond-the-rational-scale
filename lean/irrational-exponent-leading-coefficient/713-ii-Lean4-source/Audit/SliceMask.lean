module

public import Audit.SliceVisible

/-! One family treats fixed-coordinate slices and diagonal substitutions. Reusing input coordinates, including all 117 blank positions, is permitted. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Slice
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n : ℕ} {R S K : Type} [CommRing R] [CommRing S] [Field K]

abbrev Mask (k : ℕ) := Fin k → Option (Fin 117)
abbrev Aux (k : ℕ) := Axis k ⊕ Fin 117 ⊕ Fin k
abbrev Data (k n : ℕ) := Param k n ⊕ Aux k

def place (m : Mask k) (c : Fin k → R) (v : Fin 117 → R) (j : Fin k) :=
  match m j with
  | none => c j
  | some i => v i

def free (m : Mask k) (c u : Fin k → R) := ∃ v, u=place m c v

def pack (d : Frame k R) (t : Fin 117 → R) (c : Fin k → R) : Aux k → R :=
  Sum.elim d (Sum.elim t c)

def restricted (a : Param k n → K) (b : Aux k → K) (m : Mask k) (u : Fin k → K) :=
  Lands a (b ∘ Sum.inl) (b ∘ Sum.inr ∘ Sum.inl) u ∧ free m (b ∘ Sum.inr ∘ Sum.inr) u

def slice (n : ℕ) (m : Mask k) : QE.Relation (Data k n) (Fin k) :=
  fun _ _ _ q => restricted (q ∘ Sum.inl) (q ∘ Sum.inr) m

theorem free_visible (m : Mask k) (c u : Fin k → R) :
    QE.Visible fun w : QE.Env R => free m (w.φ ∘ c) (w.φ ∘ u) := by
  let P : QE.Family R (Fin 117) := fun _ _ _ g v => (g ∘ u)=place m (g ∘ c) v
  have h : QE.Definable P := by
    intro S _ g v
    apply (QE.all fun j => QE.atom (g (u j)-place m (g ∘ c) v j)).iff
    intro w
    change _ ↔ _=_
    rw [funext_iff]
    apply forall_congr'
    intro j
    cases h : m j <;> simp [place,h,sub_eq_zero]
  exact h.some

theorem parametric (n : ℕ) (m : Mask k) : QE.Parametric (slice n m) := by
  intro R _ q u
  let b := q ∘ Sum.inr
  exact (visible (q ∘ Sum.inl) (b ∘ Sum.inl) (b ∘ Sum.inr ∘ Sum.inl) u).and
    (free_visible m (b ∘ Sum.inr ∘ Sum.inr) u)

end Turaudit.Slice
