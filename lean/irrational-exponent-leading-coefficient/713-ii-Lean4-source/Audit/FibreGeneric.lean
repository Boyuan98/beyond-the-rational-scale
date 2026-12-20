module

public import Audit.FibreGenerate

/-! For algebraically independent coefficients over the defining field, every section with at least one input coordinate fixed is finite. The fixed value need not belong to that field. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Fibre
open Finset Freedom OrbitRows Slice
open scoped Classical
variable {k n m b : ℕ} {K F : Type} [Field K] [Field F] [Algebra F K]

theorem generic [IsAlgClosed K] (hr : Room F K)
    {a : Param k n → K} {d : Frame k K} {t : Fin 117 → K}
    (h : Good a) (hd : Proper d)
    (ha : ∀ D : IntermediateField F K, ∀ i, a i∈D)
    (hD : ∀ D : IntermediateField F K, ∀ i, d i∈D)
    (ht : ∀ D : IntermediateField F K, ∀ i, t i∈D)
    (p : Coef k b m → K) (hp : AlgebraicIndependent F p)
    (hk : b*117+1=k) (hm : k<m) (L : Finset (Fin k)) (hL : L.card<k)
    (c : Fin k → K) :
    {x | Box (Fits a d t p) L c x}.Finite := by
  by_contra he
  obtain ⟨J,v,hJ,hj,hu⟩ := minimal L c (P:=Fits a d t p) he
  have hv : Active (works (setup a d t) p) J v := hu
  obtain ⟨x,y,hx,hi,hf⟩ := hv.sample hr hp
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (min_le_left J.card 117)
    (s:=J)
  have hg := generate h hd ha hD ht (hc.le.trans (min_le_right _ _)) hi hx
  have hs := (independent_card hf _ hg).trans (card_vals _)
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,mul_one,Fintype.card_fin,
    entry_card b m hT] at hs
  simp only [Coef,Fintype.card_prod,Fintype.card_fin] at hs
  exact (room k b m _ _ hk hm hj (hJ.trans_lt hL) hc).not_ge hs

end Turaudit.Fibre
