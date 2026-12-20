module

public import Audit.TableBudget
public import Audit.Reduction

/-! From a genuine cleaned host, using n as the external bound on its order. The estimates are uniform in h, in the host size and in the forbidden graph. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Filter Real
open scoped Classical
variable {N e b h : ℝ} {k n q : ℕ} {s : UnitScale}
variable {v m : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin v)}

theorem Ranges.input (w : Ranges (Real.sqrt n) (eta k) (delta k) s q)
    (hh : (n:ℝ)^minPower k ≤ h) (hg : CleanHost H k 2 n h G) : Data s G q := by
  let N := Real.sqrt n
  let e := eta k
  have hn : (n:ℝ) = N^2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have he : 0<e := w.ep
  have hn' : 0<N := w.positive
  obtain ⟨hv,_,_,hedges,hlo,hup,hma⟩ := hg
  have hc : N^(1-e) ≤ h := by
    rw [hn,LossPower.root_pow hn'.le,minPower,show 2*((1-eta k)/2)=1-eta k by ring] at hh
    exact hh
  have hV : (Fintype.card (Fin v):ℝ) ≤ N^2 := by
    rw [Fintype.card_fin,← hn]
    exact_mod_cast hv
  have hd : ∀ x, (G.degree x:ℝ) ≤ N^(1+e) := fun x =>
    (Nat.cast_le.mpr (hup x)).trans (LossPower.cap_range w.toScale hn).2
  have hP := w.paths hV hd hma.le
  refine ⟨?_,?_,?_,?_,?_,w.load hP,w.small_q⟩
  · intro x
    have hi := (w.upper 1 1000 (r:=1-e) (by push_cast; unfold e; linarith [w.ep])).trans
      (hc.trans (hlo x))
    exact_mod_cast hi
  · intro x
    have hi := (hd x).trans (w.lower 1 1006 (by push_cast;unfold e;linarith [w.ep]))
    exact_mod_cast hi
  · have hN : (s.M 3 3000:ℝ) ≤ (n:ℝ)*h := by
      apply (w.upper 3 3000 (r:=2+(1-e)) (by push_cast;unfold e;linarith [w.ep])).trans
      rw [rpow_add hn',rpow_two,← hn]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    have hi : (s.M 3 3000:ℝ) ≤ 2*G.edgeFinset.card := by linarith
    exact_mod_cast hi
  · rw [← rpow_two] at hV
    have hi := hV.trans (w.lower 2 2012 (by push_cast;linarith [w.ep]))
    exact_mod_cast hi
  · apply hP.trans
    apply le_trans (Nat.mul_le_mul_left _ w.small_q)
    rw [s.mul]

theorem from_clean (hk : 10^40<k) :
    ∀ᶠ n : ℕ in atTop, ∃ (s : UnitScale) (q : ℕ), Ranges (Real.sqrt n) (eta k) (delta k) s q ∧
      ∀ (h : ℝ), (n:ℝ)^minPower k ≤ h → ∀ (v m : ℕ) (H : SimpleGraph (Fin m))
        (G : SimpleGraph (Fin v)), CleanHost H k 2 n h G → Data s G q := by
  filter_upwards [window_eventually hk] with n hn
  obtain ⟨s,q,w⟩ := hn.ranges
  exact ⟨s,q,w,fun _ hh _ _ _ _ hg => w.input hh hg⟩

end Turaudit.Boards
