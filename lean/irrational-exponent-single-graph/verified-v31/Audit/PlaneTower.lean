module

public import Audit.Intercept
public import Audit.LabPower

/-! The outer extension and a reindexing of its intercept coordinates. A slope is specified by literal avoidance of the base field. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PlaneModel
open Finset Module Readout
open scoped Classical
variable {k : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

def Off (L : Type) [Field L] [Algebra L K] (x : K) := ∀ a : L, algebraMap L K a≠x

def vector (L : Type) [Field L] [Algebra L K] (k : ℕ) (x b : K) (i : Fin k) :=
  Algebra.trace L K (b*x^i.val)

theorem vector_bijective [Fintype L] [Fintype K] (hd : finrank L K=k)
    (hk : k.Prime) {x : K} (hx : Off L x) :
    Function.Bijective (vector L k x) := by
  subst k
  exact PlaneField.intercept_bijective hk hx

structure Tower (k : ℕ) where
  a : Lab k
  K : Type
  [field : Field K]
  [finite : Fintype K]
  [alg : Algebra a.L K]
  dim : finrank a.L K=k
  prime : k.Prime
  wide : 118≤k

attribute [instance] Tower.field Tower.finite Tower.alg

variable (T : Tower k)

theorem Tower.card : Fintype.card T.K=(Fintype.card T.a.L)^k :=
  (Module.card_eq_pow_finrank (K:=T.a.L) (V:=T.K)).trans (by rw [T.dim])

theorem extend (hk : k.Prime) (hw : 118≤k) {p : ℕ} (hp : p.Prime)
    (a : Lab k) [CharP a.L p] :
    ∃ T : Tower k, T.a=a := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero k := ⟨hk.ne_zero⟩
  let K := FiniteField.Extension a.L p k
  let : Fintype K := Fintype.ofFinite _
  exact ⟨⟨a,K,FiniteField.finrank_extension a.L p k,hk,hw⟩,rfl⟩

end Turaudit.PlaneModel
