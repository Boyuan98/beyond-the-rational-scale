module

public import Audit.FibreEntries

/-! When all but at most 117 output coordinates are known, the others are forced into the same relative algebraic closure by the uniform slice theorem. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Fibre
open Finset Freedom OrbitRows Slice
open scoped Classical
variable {k n : ℕ} {K F : Type} [Field K] [Field F] [Algebra F K]

theorem mask {T : Finset (Fin k)} (hT : T.card≤117) (u : Fin k → K) :
    ∃ h : Mask k, free h (fun j => if j∈T then 0 else u j) u := by
  obtain ⟨e⟩ : Nonempty (↥T ↪ Fin 117) := Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_fin,Fintype.card_coe])
  let h : Mask k := fun j => if hj : j∈T then some (e ⟨j,hj⟩) else none
  let v := Function.extend e (fun j => u j.val) (fun _ => 0)
  refine ⟨h,v,?_⟩
  funext j
  by_cases hj : j∈T
  · simp [place,h,hj,v,e.injective.extend_apply]
  simp [place,h,hj]

theorem fill [IsAlgClosed K] (s : Finset K) {a : Param k n → K} {d : Frame k K}
    {t : Fin 117 → K} {u : Fin k → K} (h : Good a) (hd : Proper d)
    (ha : ∀ i, a i∈span F s) (hD : ∀ i, d i∈span F s)
    (ht : ∀ i, t i∈span F s)
    {T : Finset (Fin k)} (hT : T.card≤117)
    (hu : Lands a d t u) (hw : ∀ j∉T, u j∈span F s) : ∀ j, u j∈span F s := by
  obtain ⟨m,hm⟩ := mask hT u
  apply h.recover s hd ha hD ht _ hu hm
  intro i
  split
  · exact zero_mem _
  exact hw i (by assumption)

end Turaudit.Fibre
