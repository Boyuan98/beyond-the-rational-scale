module

public import Audit.ProjectiveRetain

/-! Compare two proposed transformations on every point at which both are defined. The two levels are unrelated. The only data discarded are explicitly bounded poles. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Vectors PlaneModel Separation
open scoped Classical
open Level OrbitRows
variable {k n d : ℕ} {R K : Type} [Field R] [Field K] {τ : R ≃+* R}
    {g : R →+* K} {P : Finset (R × R)} {A : Maps k K}
variable [NeZero k] {a : Param k n → K} {t : Fin 117 → K}

def Test (a : Param k n → K) (A : Maps k K) (t : Fin 117 → K) (x : Columns k K) :=
  Open (act A x) ∧ energy a (read (act A x))=t

def Works (a : Param k n → K) (τ : R ≃+* R) (g : R →+* K)
    (A : Maps k K) (t : Fin 117 → K) (P : Finset (R × R)) :=
  Regular A ∧ ∀ p∈P, Open (act A (tupleAt k τ g p)) →
    energy a (read (act A (tupleAt k τ g p)))=t

omit [NeZero k] in
theorem Works.test {p : R × R} (h : Works a τ g A t P) (hp : p∈P)
    (hh : p∉poles P τ g A) : Test a A t (tupleAt k τ g p) := by
  have he : Open (act A (tupleAt k τ g p)) := by
    by_contra h
    exact hh (mem_filter.mpr ⟨hp,h⟩)
  exact ⟨he,h.2 p hp he⟩

omit [NeZero k] in
theorem both [Fintype R] {U : Bool → Maps k K} {t : Bool → Fin 117 → K}
    (h : ∀ e, Works a τ g (U e) (t e) P) :
    ∃ S : Finset (R × R), P.card≤2*(k*Fintype.card R)+S.card ∧
      ∀ p∈S, ∀ e, Test a (U e) (t e) (tupleAt k τ g p) := by
  let T := fun e => poles P τ g (U e)
  let M := univ.biUnion T
  have hm : M.card≤2*(k*Fintype.card R) :=
    card_biUnion_le.trans ((sum_le_sum (fun e _ => poles_card P τ g (h e).1)).trans (by simp))
  refine ⟨P \ M,?_,?_⟩
  · have ht := Nat.sub_le_iff_le_add.mp (le_card_sdiff M P)
    omega
  intro p hp e
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  exact (h e).test hp (fun he => hn (mem_biUnion.mpr ⟨e,mem_univ _,he⟩))

theorem encoding_injective {v : Fin k → K} {w : R × R → Input k K}
    (hw : ∀ p, FieldGrid.picture v (w p)=OrbitRows.via g (twist τ p)) :
    Function.Injective w := by
  intro p q h
  have he := congrFun ((hw p).symm.trans
    ((congrArg (FieldGrid.picture v) h).trans (hw q))) 0
  simp only [OrbitRows.via,twist,Fin.val_zero,pow_zero,Prod.mk.injEq] at he
  exact Prod.ext (g.injective he.1) (g.injective he.2)

end Turaudit.Projective
