module

public import Audit.LevelShift

/-! The common value of a conjugate orbit is represented over the base field, for every choice of the integer polynomials. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Level
open Finset PlaneModel QE
open scoped Classical
variable {k : ℕ} [NeZero k] {K : Type} [Field K]

theorem advance_row {τ : K ≃+* K} (ho : τ^k=1) (hk : 1<k) (p : K × K) (j : Fin k) :
    τ.toRingHom ∘ flatten (shift j (twist τ p)) =
    flatten (shift j (shift 1 (twist τ p))) := by
  funext i
  cases i with
  | mk n e =>
    cases e
    · exact advance ho hk (j+n) p.1
    · exact advance ho hk (j+n) p.2

theorem invariant (f : System k) {τ : K ≃+* K} (ho : τ^k=1) (hk : 1<k) (p : K × K)
    (i : Fin 117) : τ (score f (twist τ p) i)=score f (twist τ p) i := by
  apply Eq.trans _ (congrFun (rotate f (twist τ p) 1) i)
  change τ.toRingHom (∑ j : Fin k, value (flatten (shift j (twist τ p))) (f i))=_
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [value_natural,advance_row ho hk]

theorem base (f : System k) (T : Tower k) (p : T.K × T.K) :
    ∃ t : Fin 117 → T.a.L,
      ∀ i, algebraMap T.a.L T.K (t i) = score f (twist (Outer.rot T) p) i := by
  choose t ht using fun i => Outer.fixed T _ (invariant f (Outer.rot_order T) T.prime.one_lt p i)
  exact ⟨t,ht⟩

end Turaudit.Level
