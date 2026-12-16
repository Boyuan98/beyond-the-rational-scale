module

public import Audit.CubicPositions

/-! The three bases and the fresh transversal witnesses give an ordinary injective R₀-copy in precisely the prescribed order. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset SimpleGraph Rect
open scoped Classical
variable {W : Type*} {n : ℕ} {G : SimpleGraph W} {v : Tri W} {f : R0.Pt n → W}
    {g : R0.Link n → W} {S : Finset W} {hn : R0.Legal n} {K : ℕ}

def line (v : Tri W) (g : R0.Link n → W) : R0.Ln n → W
  | .base a => Low.list3 v a
  | .cross j => g j

def reserved (S : Finset W) (v : Tri W) (f : R0.Pt n → W) :=
  S ∪ univ.image (Low.list3 v) ∪ univ.image f

theorem list_inj (h : distinct v) : Function.Injective (Low.list3 v) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  rintro (_|(_|_)) (_|(_|_)) <;> simp [Low.list3,h₁,h₂,h₃,h₁.symm,h₂.symm,h₃.symm]

theorem line_inj (hv : distinct v) (hg : Function.Injective g)
    (ho : ∀ j, g j ∉ reserved S v f) : Function.Injective (line v g) := by
  have h (i : Option Bool) (j : R0.Link n) : Low.list3 v i ≠ g j :=
    fun he => ho j (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨i,mem_univ _,he⟩)))
  rintro (a|j) (b|k) he
  · exact congrArg _ (list_inj hv he)
  · exact False.elim (h a k he)
  · exact False.elim (h b j he.symm)
  · exact congrArg _ (hg he)

theorem obstructed_roles (hb : Pairing.Stops (Glue.small hn) G K (vec (target f)) S)
    (hf : Function.Injective f) (hv : distinct v)
    (hs : ∀ i, Low.list3 v i ∉ S) (ho : ∀ p, f p ∉ S)
    (hne : ∀ p i, f p ≠ Low.list3 v i)
    (ha : ∀ p i, R0.inc p (.base i) → G.Adj (f p) (Low.list3 v i))
    (hg : Function.Injective g) (hx : ∀ j, g j ∉ reserved S v f)
    (hh : ∀ j i, G.Adj (vec (slot f j.val.1 j.val.2) i) (g j)) : False := by
  have h₁ : Function.Injective (Sum.elim f (line v g)) := by
    apply Wire.sum_inj hf (line_inj hv hg hx)
    rintro p (a|j) he
    · exact hne p a he
    · exact hx j (mem_union_right _ (mem_image.mpr ⟨p,mem_univ _,he⟩))
  have h₂ : ∀ p l, R0.inc p l → G.Adj (f p) (line v g l) := by
    rintro p (a|j) hl
    · exact ha p a hl
    · obtain ⟨k,hk⟩ := slot_hit f j hl
      rw [hk]
      exact hh j k
  let z : (Inc.graph (Glue.small hn).inc).Copy G :=
    ⟨⟨Sum.elim f (line v g),by
      rintro (p|l) (q|j) h
      · exact False.elim h
      · exact h₂ p j h
      · exact (h₂ q l h).symm
      · exact False.elim h⟩,h₁⟩
  obtain ⟨a,hz⟩ := hb.hits z (fun i => (slot_tag hn f i).symm)
  rcases a with p|(i|j)
  · exact ho p hz
  · exact hs i hz
  · exact hx j (mem_union_left _ (mem_union_left _ hz))

theorem obstructed (hb : Pairing.Stops (Glue.small hn) G K (vec (target f)) S)
    (hf : Function.Injective f) (hv : distinct v)
    (hs : ∀ i, Low.list3 v i ∉ S) (ho : ∀ p, f p ∉ S)
    (ha : ∀ p i, G.Adj (f p) (Low.list3 v i))
    (hg : Function.Injective g) (hx : ∀ j, g j ∉ reserved S v f)
    (hh : ∀ j i, G.Adj (vec (slot f j.val.1 j.val.2) i) (g j)) : False :=
  obstructed_roles hb hf hv hs ho (fun p i => (ha p i).ne) (fun p i _ => ha p i) hg hx hh

end Turaudit.Cubic
