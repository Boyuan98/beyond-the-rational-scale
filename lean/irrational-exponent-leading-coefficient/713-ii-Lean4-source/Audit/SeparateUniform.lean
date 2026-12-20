module

public import Audit.SeparateTest

/-! Use one bounded-degree equation on each projected set, irrespective of which pairs coincide. The bound is independent of the characteristic and of both levels. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Separation
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n d N : ℕ} {R S K F : Type} [CommRing R] [CommRing S] [Field K] [Field F] [Algebra F K]
variable [NeZero k] {b : Pair k K} {a : Param k n → K}
    {π : Fin d → Coord k} {c : Bool}
variable [IsAlgClosed K]

def projection (n : ℕ) (π : Fin d → Coord k) :
    QE.Relation (Param k n ⊕ Shared k) (Fin d) :=
  fun K _ _ v y => part n π false K v y ∨ part n π true K v y

theorem projection_regular (n : ℕ) (π : Fin d → Coord k) : QE.Parametric (projection n π) :=
  fun _ _ v y => ((parametric n π false) _ v y).or ((parametric n π true) _ v y)

def Separates (d : ℕ) (a : Param k n → K) :=
  ∀ b : Pair k K, Valid b → ∀ π : Fin d → Coord k,
    QE.Thin (projection n π K (Sum.elim a b))

theorem uniform (k n d : ℕ) [NeZero k] :
    QE.Uniform (I:=Param k n) (fun _ _ _ a => Slice.Good a ∧ Separates d a) := by
  intro R _ a
  let P : QE.Family R (Shared k) := fun K _ _ g b => Valid b → ∀ π : Fin d → Coord k,
    QE.Thin (projection n π K (Sum.elim (g ∘ a) b))
  have hp : QE.Definable P := by
    intro S _ g b
    have ht := QE.all fun π : Fin d → Coord k =>
      (projection_regular n π).thin S (Sum.elim (g ∘ a) b)
    apply ((valid_visible b).not.or ht).iff
    intro w
    rw [or_iff_not_imp_left,not_not]
    unfold P
    have he : w.φ ∘ Sum.elim (g ∘ a) b = Sum.elim ((w.φ.comp g) ∘ a) (w.φ ∘ b) := by
      funext i
      cases i <;> rfl
    rw [he]
  exact ((Slice.uniform k n) _ a).and hp.every

theorem bound (k n d : ℕ) [NeZero k] :
    ∃ D, ∀ (K : Type) [Field K] [IsAlgClosed K]
      (a : Param k n → K) (b : Pair k K), Separates d a → Valid b →
      ∀ π : Fin d → Coord k, QE.Bound D
        (fun y => ∃ z, (∀ e, Accept a b z e) ∧ z ∘ π=y) := by
  choose D hD using fun π : Fin d → Coord k => (projection_regular n π).bound
  refine ⟨univ.sup D,?_⟩
  intro K _ _ a b ha hb π
  obtain ⟨p,hp,ht,he⟩ := hD π K (Sum.elim a b) (ha b hb π)
  refine ⟨p,hp,ht.trans (le_sup (mem_univ π)),?_⟩
  rintro y ⟨z,hz,rfl⟩
  apply he
  by_cases h : Collision b z
  · exact Or.inr ⟨z,⟨hz,h⟩,rfl⟩
  exact Or.inl ⟨z,⟨hz,h⟩,rfl⟩

end Turaudit.Separation
