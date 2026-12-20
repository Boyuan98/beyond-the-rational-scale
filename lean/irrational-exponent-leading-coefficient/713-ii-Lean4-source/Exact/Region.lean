module

public import Exact.CutHost

/-! Close a region under all sufficiently rich opposite vertices, preserving the two marked shores. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Transport Boards LeafSupply Catalog Pairing Filter Real
open scoped Classical

namespace Shore

variable {W : Type} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {C : Set Model} {m : ℕ}
    {p : Routing.Plan (Routing.comp T K N) N} {V : Finset (↥p.W)}

theorem full (r : Symbols.Region C m p h V) :
    ∃ t : Symbols.Region C m p h V, t.lines = lines G t.points (threshold N) := by
  let L := lines G r.points (threshold N)
  have hp : 0 < threshold N := Real.rpow_pos_of_pos r.ambient.large.pos _
  have hu : r.lines ⊆ L := fun j hj => line_iff.mpr (r.stock.many j hj)
  have he := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hu)
  have hs : Stock T N (raw p V) r.a r.points L := by
    refine ⟨r.stock.left,r.stock.right,r.stock.points,r.stock.lines.trans he,
      r.stock.outside,?_,fun _ hj => line_iff.mp hj,r.stock.leaves⟩
    intro j hj d
    have hy : 0 < (near G r.points j).card := by exact_mod_cast hp.trans_le (line_iff.mp hj)
    obtain ⟨x,hx⟩ := card_pos.mp hy
    obtain ⟨hx,ha⟩ := near_iff.mp hx
    exact fun eq => r.stock.outside x hx d (eq.symm ▸ ha.symm)
  have hd : Density G N h r.points L := by
    obtain ⟨S,hS,hl,hm⟩ := r.density.strong
    refine ⟨r.density.points,r.density.lines.trans he,
      r.density.many.trans (Nat.cast_le.mpr (card_le_card ?_)),S,hS.trans hu,hl,hm⟩
    intro z hz
    obtain ⟨hx,hy⟩ := mem_choices.mp hz
    obtain ⟨hy,ha⟩ := near_iff.mp hy
    exact mem_choices.mpr ⟨hx,near_iff.mpr ⟨hu hy,ha⟩⟩
  exact ⟨{r with lines := L,stock := hs,density := hd},rfl⟩

theorem located (r : Symbols.Region C m p h V) {Z : W → Prop}
    (hz : SplitAt G Z) (hv : Z T.P.v) :
    (∀ x∈r.points, Z x) ∧ (∀ y∈r.lines, ¬Z y) := by
  have ht : 0 < threshold N := Real.rpow_pos_of_pos r.ambient.large.pos _
  have h₁ : ∀ x∈r.points, Z x := by
    intro x hx
    obtain ⟨e,he,hh,_⟩ := r.stock.leaves x hx ∅ (by simpa using ht)
    have ha := (hz (Tables.on_frame (in_first he))).mpr ((hz T.base.1).mp hv)
    have hb : G.Adj (first e) (main T e) := T.physical.witness _ (in_tab (main_cell he)) _ (.inl rfl)
    exact (hz hh.onLine).mpr ((hz hb).mp ha)
  refine ⟨h₁,?_⟩
  intro y hy
  have h₂ : 0 < (near G r.points y).card := by exact_mod_cast ht.trans_le (r.stock.many y hy)
  obtain ⟨x,hx⟩ := card_pos.mp h₂
  obtain ⟨hx,ha⟩ := near_iff.mp hx
  exact (hz ha.symm).mp (h₁ x hx)

end Shore
end Turaudit.Exact
