module

public import Audit.SliceMask
public import Audit.OrbitCoincide

/-! All-mask finite fibres form a uniform formula in the system coefficients. This permits a single integral specialization for every choice of frame and level. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Slice
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n : ℕ} {K : Type} [Field K] [IsAlgClosed K]

def Good (a : Param k n → K) :=
  ∀ b : Aux k → K, Proper (b ∘ Sum.inl) →
    ∀ m, {u | restricted a b m u}.Finite

theorem uniform (k n : ℕ) : QE.Uniform (I:=Param k n) (fun _ _ _ a => Good a) := by
  intro R _ a
  let P : QE.Family R (Aux k) := fun _ _ _ g b => Proper (b ∘ Sum.inl) →
    ∀ m, {u | restricted (g ∘ a) b m u}.Finite
  have hp : QE.Definable P := by
    intro S _ g b
    have ht := QE.all fun m : Mask k =>
      (parametric n m).finite S (Sum.elim (g ∘ a) b)
    apply ((proper_visible (b ∘ Sum.inl)).not.or ht).iff
    intro w
    exact or_iff_not_imp_left.trans (by rw [not_not];exact Iff.rfl)
  exact hp.every

omit [IsAlgClosed K] in
theorem Good.apply {a : Param k n → K} (h : Good a) {d : Frame k K} (hd : Proper d)
    (t : Fin 117 → K) (m : Mask k) (c : Fin k → K) :
    {u | Lands a d t u ∧ free m c u}.Finite :=
  h (pack d t c) hd m

theorem Good.recover {F : Type} [Field F] [Algebra F K] (s : Finset K)
    {a : Param k n → K} (h : Good a) {d : Frame k K} (hd : Proper d)
    {t : Fin 117 → K} {m : Mask k} {c u : Fin k → K}
    (ha : ∀ i, a i∈span F s) (hD : ∀ i, d i∈span F s)
    (ht : ∀ i, t i∈span F s) (hc : ∀ i, c i∈span F s)
    (hu : Lands a d t u) (hf : free m c u) : ∀ j, u j∈span F s := by
  let p := Sum.elim a (pack d t c)
  have hp : ∀ i, p i∈span F s := by
    rintro (i|i|i|i)
    · exact ha i
    · exact hD i
    · exact ht i
    exact hc i
  exact (parametric n m).in_span s p hp (h.apply hd t m c) u ⟨hu,hf⟩

end Turaudit.Slice
