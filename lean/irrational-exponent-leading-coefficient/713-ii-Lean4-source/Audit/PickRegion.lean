module

public import Audit.PickHeights

/-! Translate the surviving cycles into menus. Expansion returns to the original panel, without imposing either dyadic restriction on a replacement row. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pick
open Finset SimpleGraph Cubic Rect Steps High Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {D : Board W W} {G : SimpleGraph W} {A : Finset (W × W)}
    {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}
    {B g q K n : ℕ} {v i : W} {hn : R0.Legal n}
variable {T U : Finset (Square W)} {c z : W}

structure Region (D : Board W W) (Γ T : Finset (Square W)) (B g : ℕ) : Prop where
  panel : Panel D Γ
  subset : T ⊆ orientSet D Γ
  levels : ∀ t ∈ T, height D (place t) ≤ g ∧ g ≤ 2*height D (place t)
  equal : Steps.Uniform T place item B
  posB : 0<B
  posg : 0<g

theorem region (h : Panel D Γ) (hg : Inside G (tableOf D)) (hr : ∀ x, G.degree x ≤ K) :
    ∃ T : Finset (Square W), ∃ B g : ℕ, Region D Γ T B g ∧
      Γ.card ≤ 2*bins K*bins Γ.card*T.card := by
  obtain ⟨U,g,hu,hg',hl,hc⟩ := by_height h hg hr
  obtain ⟨T,B,ht,hb,he,hm⟩ := Steps.classify U place item
  have hw : U ⊆ Γ := hu.trans (filter_subset _ _)
  refine ⟨T,B,g,⟨h,ht.sub.trans hu,fun t hy => hl t (ht.sub hy),he,hb,hg'⟩,?_⟩
  rw [mul_assoc _ (bins Γ.card)]
  exact hc.trans (Nat.mul_le_mul_left _ (hm.trans (Nat.mul_le_mul_right _
    (bins_mono (card_le_card hw)))))

theorem Region.at_active (h : Region D Γ T B g) (he : (v,i) ∈ active T) :
    i ∈ D.N v ∧ height D (v,i) ≤ g ∧ g ≤ 2*height D (v,i) ∧
    (fan T v i).card ≤ B ∧ B ≤ 2*(fan T v i).card := by
  obtain ⟨t,ht,hx⟩ := mem_image.mp he
  have hn := h.panel.legal _ _ _ _ (mem_filter.mp (h.subset ht)).1
  have hm := h.equal t ht
  unfold fan
  have hm' := h.levels t ht
  have hf : (place t).2 ∈ D.N (place t).1 := hn.first
  rw [hx] at hm hm' hf
  exact ⟨hf,hm'.1,hm'.2,hm⟩

theorem Region.card (h : Region D Γ T B g) (v i : W) : (fan T v i).card ≤ B := by
  rcases (fan T v i).eq_empty_or_nonempty with hh|⟨⟨c,z⟩,hx⟩
  · simp [hh]
  · exact (h.at_active (mem_image.mpr ⟨_,mem_fan.mp hx,rfl⟩)).2.2.2.1

theorem Region.corner (h : Region D Γ T B g) (he : (c,z) ∈ fan T v i) :
    Corner D v z i c :=
  h.panel.legal _ _ _ _ (mem_filter.mp (h.subset (mem_fan.mp he))).1

theorem Region.menu (h : Region D Γ T B g) :
    Menus D Γ (fan T) B g (active T) ((B+1)/2) := by
  refine ⟨⟨h.card,fun _ _ _ _ he => (h.corner he).first,fun _ _ _ _ he => (h.corner he).second,
    fun _ _ _ _ he => (h.corner he).selected,fun _ _ _ _ he => (h.corner he).both,?_,?_⟩,?_,
    fun _ _ he => (h.at_active he).2.1,fun _ _ _ _ he => ⟨(h.corner he).points,(h.corner he).rows⟩⟩
  · intro v i c z he
    have hx := mem_fan.mp he
    exact (mem_filter.mp (h.subset hx)).2.trans (h.levels _ hx).1
  · intro v i c z he
    exact h.panel.expand _ _ _ _ (mem_filter.mp (h.subset (mem_fan.mp he))).1
  · intro v i he
    have hc := (h.at_active he).2.2.2.2
    omega

end Turaudit.Pick
