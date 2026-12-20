module

public import Audit.PerturbPaid
public import Audit.QEQuery
public import Audit.PerturbOrbit

/-! Data in one local assignment. The line may be degenerate away from the tests, but the system is always good over the algebraic closure. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Perturb
open Finset Matrix Fibre Slice OrbitRows
open scoped Classical
variable {k n b m : ℕ} {K : Type} [Field K]

structure Gate (k n : ℕ) (K : Type) [Field K] where
  σ : K ≃+* K
  period : σ^k=1
  a : Param k n → K
  good : Good (QE.up K ∘ a)
  d : Frame k K
  t : Fin 117 → K

def Gate.hit (A : Gate k n K) (x : K) :=
  Lands A.a A.d A.t (conjugate k A.σ x)

def Gate.fibre [NeZero k] (A : Gate k n K) (p : Rows b m K) :=
  ¬Bad (univ.erase (0:Fin k))
    (setup (QE.up K ∘ A.a) (QE.up K ∘ A.d) (QE.up K ∘ A.t))
    (QE.up K ∘ stack k A.σ p)

theorem up_char (K : Type) [Field K] : ringChar (AlgebraicClosure K)=ringChar K := by
  let : CharP (AlgebraicClosure K) (ringChar K) :=
    charP_of_injective_algebraMap (QE.up K).injective (ringChar K)
  exact ringChar.eq _ (ringChar K)

theorem choose_trial (n : ℕ) [NeZero k] (hk : k.Prime) (hb : b*117+1=k) (hm : k<m) :
    ∃ D, ∀ (K : Type) [Field K] (A : Gate k n K) (p : Rows b m K) (ζ : K),
      D<ringChar K → Proper A.d → A.σ ζ≠ζ →
      ∃ u : Attempt k b m D, A.fibre (tweak p ζ u) := by
  let L := univ.erase (0:Fin k)
  have hL : L.card<k :=
    (card_erase_lt_of_mem (mem_univ _)).trans_eq (by rw [card_univ,Fintype.card_fin])
  obtain ⟨D,hD⟩ := trial n L hL hb hm
  refine ⟨D,?_⟩
  intro K _ A p ζ hc hd hζ
  obtain ⟨u,hu⟩ := hD (AlgebraicClosure K) _ _ (QE.up K ∘ A.t)
    (QE.up K ∘ stack k A.σ p) _ A.good (hd.map (QE.up K))
    ((QE.up K).injective.comp (distinct hk A.period hζ)) (by rwa [up_char])
  exact ⟨u,by rw [Gate.fibre,stack_tweak];exact hu⟩

end Turaudit.Perturb
