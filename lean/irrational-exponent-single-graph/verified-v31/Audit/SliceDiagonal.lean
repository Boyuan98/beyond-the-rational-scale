module

public import Audit.SliceGeneric

/-! The same all-mask condition controls the diagonal uniformly. The bound precedes every field and every choice of the polynomial coefficients. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Slice
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n : ℕ} {K L : Type} [Field K] [Field L] {g : K →+* L}

theorem map_line (g : K →+* L) (d : Frame k K) (u : Fin k → K) (j : Fin k) (l : Fin 3) :
    g (atLine d u j l)=atLine (g ∘ d) (g ∘ u) j l := by simp [atLine]

theorem Proper.map (g : K →+* L) {d : Frame k K} (h : Proper d) : Proper (g ∘ d) := by
  intro j
  obtain ⟨i,hi⟩ := h j
  exact ⟨i,by simpa [minor] using (map_ne_zero_iff g g.injective).mpr hi⟩

theorem Lands.map (g : K →+* L) {d : Frame k K} {a : Param k n → K} {u : Fin k → K}
    {t : Fin 117 → K} (h : Lands a d t u) : Lands (g ∘ a) (g ∘ d) (g ∘ t) (g ∘ u) := by
  have he : via g (imageOf d u)=imageOf (g ∘ d) (g ∘ u) := by
    funext j
    simp only [via,imageOf,map_div₀,map_line]
  refine ⟨fun j => ?_,?_⟩
  · rw [←map_line]
    exact (map_ne_zero_iff g g.injective).mpr (h.1 j)
  funext i
  rw [←he,←energy_map,h.2]
  rfl

theorem diagonal (k n : ℕ) [NeZero k] :
    ∃ D, ∀ (K : Type) [Field K] [IsAlgClosed K] (a : Param k n → K) (d : Frame k K)
        (t : Fin 117 → K), Good a → Proper d →
      ∃ T : Finset K, T.card≤D ∧ ∀ z, Lands a d t (fun _ => z) → z∈T := by
  let m : Mask k := fun _ => some 0
  obtain ⟨D,hd⟩ := (parametric n m).card 0
  refine ⟨D,?_⟩
  intro K _ _ a d t h hp
  obtain ⟨T,hT,hh⟩ := hd K (Sum.elim a (pack d t 0)) (h.apply hp t m 0)
  exact ⟨T,hT,fun z hz => hh (fun _ => z) ⟨hz,fun _ => z,rfl⟩⟩

end Turaudit.Slice
