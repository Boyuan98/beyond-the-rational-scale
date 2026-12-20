module

public import Audit.FibreGeneric
public import Audit.FibreBad

/-! A single polynomial with uniformly bounded total degree vanishes at every bad array. Its degree bound precedes all choices of fields, equations, lines and levels. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Fibre
open Finset Freedom OrbitRows Slice
open scoped Classical
variable {k n m b : ℕ} {K : Type} [Field K] [IsAlgClosed K]

theorem thin (L : Finset (Fin k)) (hL : L.card<k) (hk : b*117+1=k) (hm : k<m)
    {a : Param k n → K} {d : Frame k K} (t : Fin 117 → K)
    (h : Good a) (hd : Proper d) :
    QE.Thin (badSet n b m L K (setup a d t)) := by
  let g := algebraMap K (Big K)
  have he := extend (parametric n b m L).thin g (setup a d t)
  apply he.mpr
  by_contra hn
  obtain ⟨p,hp⟩ := Freedom.generic (big K) (Coef k b m)
  have hv := (parametric n b m L).independent (setup a d t) hn p hp
  have hh : Good (g ∘ a) := (extend (Slice.uniform k n) g a).mp h
  apply hv
  intro c
  exact generic (big K) hh (hd.map g) (t:=g ∘ t)
    (fun D i => D.algebraMap_mem _) (fun D i => D.algebraMap_mem _)
    (fun D i => D.algebraMap_mem _) p hp hk hm L hL c

theorem exception (n : ℕ) (L : Finset (Fin k)) (hL : L.card<k) (hk : b*117+1=k) (hm : k<m) :
    ∃ D, ∀ (K : Type) [Field K] [IsAlgClosed K] (a : Param k n → K)
      (d : Frame k K) (t : Fin 117 → K), Good a → Proper d →
      QE.Bound D (badSet n b m L K (setup a d t)) := by
  obtain ⟨D,hd⟩ := (parametric n b m L).bound
  exact ⟨D,fun _ _ _ _ _ _ ha hp => hd _ _ (thin L hL hk hm _ ha hp)⟩

end Turaudit.Fibre
