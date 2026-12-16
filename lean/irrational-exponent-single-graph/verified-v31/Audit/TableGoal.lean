module

public import Audit.TableInput
public import Audit.TableOptions
public import Audit.TableSimple
public import Audit.FoldHost

/-! The table lemma on an actual ordinary host. State the epsilon and delta conclusions on the original scale, including the concrete table used by the single graph. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Wire Filter Real
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {s : UnitScale}
variable {T : Tables s G q} {j l x y a b z : W} {i r : Bool}
variable {N b₀ : ℝ} {k m v n : ℕ} {h : ℝ}

structure Bounds (N b₀ : ℝ) (T : Tables s G q) : Prop where
  common : N^(1-epsilon) ≤ T.V.card
  index : ∀ f, ((T.indices f).card:ℝ) ≤ N^(1+epsilon)
  degree : ∀ i x, x ∈ T.V → N^(1-epsilon) ≤ ((T.book i).support x).card
  paths : ∀ i x, x ∈ T.V → ∀ y, y ∈ T.V →
    N^(3-epsilon) ≤ ((T.book i).roads T.X x y).card
  load : (q:ℝ) ≤ N^(1-b₀/2)
  privateSize : N^(1-epsilon) ≤ s.M 1 801

theorem Ranges.bounds {e : ℝ} (w : Ranges N e b₀ s q) (h : Data s G q)
    (T : Tables s G q) : Bounds N b₀ T := by
  have h₁ : N^(1-epsilon) ≤ (s.M 1 801:ℝ) := w.lower _ _ (by push_cast;linarith [w.slack,w.ep])
  refine ⟨?_,?_,?_,?_,w.qmax,h₁⟩
  · exact (w.lower 1 390 (by push_cast;linarith [w.slack,w.ep])).trans (Nat.cast_le.mpr T.large)
  · intro f
    exact (Nat.cast_le.mpr ((T.index_bound f).trans (h.upper _))).trans
      (w.upper 1 1006 (by push_cast;linarith [w.slack,w.ep]))
  · exact fun i x hx => h₁.trans (Nat.cast_le.mpr (T.degree i (T.inside hx)))
  · exact fun i x hx y hy => w.paths_lower.trans (Nat.cast_le.mpr (T.roads i x hx y hy))

theorem tables (hk : 10^40<k) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, (n:ℝ)^minPower k ≤ h →
      ∀ (v m : ℕ) (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin v)),
      CleanHost H k 2 n h G →
      ∃ (s : UnitScale) (q : ℕ) (T : Tables s G q),
        Ranges (Real.sqrt n) (eta k) (delta k) s q ∧ Data s G q ∧
        Bounds (Real.sqrt n) (delta k) T := by
  filter_upwards [from_clean hk] with n hn
  obtain ⟨s,q,w,h₀⟩ := hn
  intro h hh v m H G hg
  have hd := h₀ h hh v m H G hg
  obtain ⟨T⟩ := hd.tables
  exact ⟨s,q,T,w,hd,w.bounds hd T⟩

end Turaudit.Boards
