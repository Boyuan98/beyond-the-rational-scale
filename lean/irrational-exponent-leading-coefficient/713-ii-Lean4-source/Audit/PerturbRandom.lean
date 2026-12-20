module

public import Audit.PerturbStart

/-! One starting choice works simultaneously for the whole labelled trial grid. Its size is measured without any real-power rounding. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Perturb
open Finset Matrix Fibre Slice OrbitRows
open scoped Classical
variable {k m b D : ℕ} {R : Type} [Field R] [Fintype R]

def bucket (b : ℕ) (V : Finset R) := Fintype.piFinset (fun _ : Fin b => V)

def rich (V : Finset R) (p : Rows b m R) := univ.filter fun x => values p x∈bucket b V

theorem rich_iff {V : Finset R} {p : Rows b m R} {x : R} :
    x∈rich V p ↔ ∀ i, Fibre.eval (p i) x∈V := by
  simp [rich,values,bucket,Fintype.mem_piFinset]

theorem size (hm : 1<m) (w : (Fin b → R) × (Fin b → R)) (ζ : R)
    (u : Attempt k b m D) (V : Finset R) :
    Trials.N (bucket b V) (offset ζ u) w=(rich V (tweak (start m w) ζ u)).card := by
  simp only [Trials.N,Trials.bit,rich,start_add hm]
  rw [←sum_boole]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : Trials.Q (offset ζ u) w i ∈ bucket b V <;> simp [h]

theorem simultaneous (hm : 1<m) (ζ : R) (V : Finset R)
    (h : 4*Fintype.card (Attempt k b m D)*Fintype.card R^b<Fintype.card R*V.card^b) :
    ∃ p : Rows b m R, ∀ u : Attempt k b m D, Fintype.card R*V.card^b≤
      2*Fintype.card R^b*(rich V (tweak p ζ u)).card := by
  have hu : (bucket b V).card=V.card^b := by rw [bucket,Fintype.card_piFinset_const]
  have hv : Fintype.card (Fin b → R)=Fintype.card R^b := by
    rw [Fintype.card_fun,Fintype.card_fin]
  obtain ⟨w,hw⟩ := Trials.all_trials (bucket b V) (offset (k:=k) (m:=m) (D:=D) ζ)
    (by rwa [hu,hv])
  refine ⟨start m w,fun u => ?_⟩
  have he := hw u
  rw [hu,hv,size hm] at he
  exact_mod_cast he

end Turaudit.Perturb
