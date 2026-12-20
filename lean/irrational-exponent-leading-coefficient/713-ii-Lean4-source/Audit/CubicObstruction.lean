module

public import Audit.CubicCopy

/-! The amount of codegree needed to fill the transversals depends on the pattern and the blocking budget only. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset SimpleGraph Rect
open scoped Classical
variable {W : Type*} [Fintype W] {n K q : ℕ} {hn : R0.Legal n}
    {G : SimpleGraph W} {J : Reln W} {f : R0.Pt n → W} {v : Tri W}

def demand (n K : ℕ) := K+3+Fintype.card (R0.Pt n)+Fintype.card (R0.Link n)+1

omit [Fintype W] in
theorem reserve_budget {S : Finset W} (hh : S.card ≤ K) :
    (reserved S v f).card+Fintype.card (R0.Link n) < demand n K := by
  have h₁ : (univ.image (Low.list3 v)).card ≤ 3 := card_image_le.trans (by simp)
  have h₂ : (univ.image f).card ≤ Fintype.card (R0.Pt n) := card_image_le.trans (by simp)
  have h₃ := (card_union_le (S ∪ univ.image (Low.list3 v)) (univ.image f)).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hh h₁)) h₂)
  unfold demand reserved
  omega

def block (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (p : Tri W) : Finset W :=
  stops (Glue.small hn) G K ⟨fun b => if b then p.2.1 else p.1,p.2.2,p.1⟩

omit [Fintype W] in
theorem controlled {p : Tri W} (h : ¬Glue.Available (Glue.small hn) G K (vec p)) :
    Pairing.Stops (Glue.small hn) G K (vec p) (block hn G K p) :=
  hits (e:=⟨fun b => if b then p.2.1 else p.1,p.2.2,p.1⟩) h

def touches (S : Finset W) (p : Tri W) := ∃ i, vec p i ∈ S

omit [Fintype W] in
theorem misses {S : Finset W} (h : ¬touches S v) (i : Option Bool) : Low.list3 v i ∉ S := by
  rintro hx
  rcases i with _|(_|_)
  · exact h ⟨0,hx⟩
  · exact h ⟨1,hx⟩
  · exact h ⟨2,hx⟩

theorem above (h : Inside G J) {p : W} (hp : p ∈ fibre (rev J) v) (i : Option Bool) :
    G.Adj p (Low.list3 v i) := by
  obtain ⟨_,hx,hy,hz⟩ := (in_fibre _).mp hp
  rcases i with _|(_|_)
  · exact h.adj _ _ hx
  · exact h.adj _ _ hy
  · exact h.adj _ _ hz

theorem forbid_box (h : Inside G J) (hv : distinct v) (hf : Function.Injective f)
    (hb : ¬Glue.Available (Glue.small hn) G K (vec (target f)))
    (hm : ¬touches (block hn G K (target f)) v)
    (ha : ∀ p, f p ∈ fibre (rev J) v ∧ f p ∉ block hn G K (target f))
    (hq : demand n K ≤ q) (hc : ∀ b i, q ≤ (fibre J (slot f b i)).card) : False := by
  have hs := controlled hb
  have : Nonempty W := ⟨v.1⟩
  let A := reserved (block hn G K (target f)) v f
  let L (j : R0.Link n) := fibre J (slot f j.val.1 j.val.2)
  obtain ⟨g,hg,hh⟩ := fresh_lists A L (fun j =>
    (reserve_budget (v:=v) (f:=f) hs.size).trans_le (hq.trans (hc _ _)))
  exact obstructed hs hf hv (misses hm) (fun p => (ha p).2)
    (fun p => above h (ha p).1) hg (fun j => (hh j).2)
    (fun j k => h.adj _ _ (hits_row J (hh j).1 k))

end Turaudit.Cubic
