module

public import Audit.CompareDilate

/-! Translate multiplication by a fixed ratio into a fixed representative plus one signed difference. The three underlying comparisons can be reused in a larger batch. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
open Transport
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}
variable {o : U} {B : Finset U} {j : ℕ} {Λ : ℝ}
variable {V : Finset U} {c d : U}

def marks (f : Labels U Z) (B : Finset U) (c x : U) (z : ↥B) :=
  (domain f B c x).image (fun u => f false (z.val,u))

theorem mark_count (h : Proper f) (z : ↥B) :
    (marks f B c x z).card=(domain f B c x).card := by
  apply card_image_iff.mpr
  exact fun u _ v _ h₀ => h.left false _ _ _ h₀

theorem mark_share {z t : ↥B} (hz : ∃ e∈marks f B c x z, e∈marks f B c x t) :
    ∃ u v : ↥B, Cost f 3 (fun w => w.g c x*w.X z.val =
      w.g c x*w.X t.val + (w.X u.val-w.X v.val)) := by
  obtain ⟨e,hu,hv⟩ := hz
  obtain ⟨u,h₁,rfl⟩ := on_image.mp hu
  obtain ⟨v,h₂,he⟩ := on_image.mp hv
  let j : ↥(domain f B c x) := ⟨u,h₁⟩
  let k : ↥(domain f B c x) := ⟨v,h₂⟩
  refine ⟨imageAt f B c x j,imageAt f B c x k,?_⟩
  apply ((Cost.diff he).both ((dilation (ratio_eq j)).both (dilation (ratio_eq k)))).map
  intro w h
  rw [←h.2.1,←h.2.2]
  have he : w.X t.val - w.X k.val=w.X z.val-w.X j.val := h.1
  linear_combination -(w.g c x)*he

def stepBound (Λ : ℝ) := 16*Λ^2

structure Translation (f : Labels U Z) (Λ : ℝ) (B : Finset U) (c x : U) where
  rep : ↥B → ↥B
  label : ↥B → Keys (stepBound Λ)
  fixed : ∀ z z', label z=label z' → rep z=rep z'
  pos : ↥B → ↥B
  neg : ↥B → ↥B
  formula : ∀ z, Cost f 3 (fun w => w.g c x*w.X z.val =
      w.g c x*w.X (rep z).val + (w.X (pos z).val-w.X (neg z).val))

theorem translate [Fintype U] [Fintype Z] (h : Scale f Λ) (hg : Good f Λ B c V) (i : ↥V) :
    Nonempty (Translation f Λ B c i.val) := by
  have hs : size Z ≤ stepBound Λ*small U Λ := by
    apply h.count.trans_eq
    have hh := h.positive
    unfold stepBound small
    field_simp
  have hc : ∀ z : ↥B, small U Λ ≤ ((marks f B c i.val z).card:ℝ) := by
    intro z
    rw [mark_count h.proper]
    exact hg.supply _ i.property
  obtain ⟨C⟩ := cover _ h.small_pos hc hs
  choose u v huv using (fun z => mark_share (C.overlap z))
  exact ⟨C.rep,C.label,C.identify,u,v,huv⟩

end Turaudit.Compare
