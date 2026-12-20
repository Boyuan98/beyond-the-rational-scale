module

public import Audit.RichPaint

/-! An edge is an ordered pair of triples with common third point. The two state coordinates, even when their numerical values coincide, remain ordered. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rich
open Finset SimpleGraph Cubic
open scoped Classical
variable {W : Type*} {T : Finset (Tri W)} {n K : ℕ} {hn : R0.Legal n}
    {G : SimpleGraph W} {χ : W → Tint}

abbrev Pair (W : Type*) := Tri W × Tri W

def arm (e : Pair W) (a : Bool) := if a then e.2 else e.1
def loc (b : Bool) (e : Pair W) := (pt b e.1,pt b e.2)
def tags (x : W × W) : Finset W := {x.1,x.2}
def edge (e : Pair W) := label e.1
def cost (T : Finset (Tri W)) (e : Pair W) : ℝ := 1 / ((FinCount.slice T label (edge e)).card:ℝ)
def table (T : Finset (Tri W)) : Darts.Table (W × W) (Pair W) W W :=
  ⟨loc, fun e => {edge e},tags,cost T⟩
def pairs (T : Finset (Tri W)) := FinCount.twins T label
def separate (e : Pair W) := ∀ b, pt b e.1≠pt b e.2
def clean (T : Finset (Tri W)) := (pairs T).filter separate

theorem member {e : Pair W} (h : e ∈ pairs T) (a : Bool) : arm e a ∈ T := by
  cases a
  · exact (FinCount.twins_mem.mp h).1.1
  · exact (FinCount.twins_mem.mp h).1.2

theorem shared {e : Pair W} (h : e ∈ pairs T) (a : Bool) : label (arm e a)=edge e := by
  cases a
  · rfl
  · exact (FinCount.twins_mem.mp h).2.symm

theorem point_tag (e : Pair W) (a b : Bool) : pt b (arm e a) ∈ tags (loc b e) := by
  cases a
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_singleton_self _)

theorem of_tag {x : W} {e : Pair W} {b : Bool} (h : x ∈ tags (loc b e)) :
    ∃ a, x=pt b (arm e a) := by
  simp only [tags,loc,mem_insert,mem_singleton] at h
  rcases h with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem tag_separation (hc : ∀ u ∈ T, Paint hn G K χ u)
    {e : Pair W} (h : e ∈ pairs T) : Disjoint (tags (loc false e)) (tags (loc true e)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,rfl⟩ := of_tag hx
  obtain ⟨b,he⟩ := of_tag hy
  have h₁ := (hc _ (member h a)).colour (some false)
  have h₂ := (hc _ (member h b)).colour (some true)
  rw [atRole,he] at h₁
  exact (by decide : some (some true) ≠ (some (some false) : Tint)) (h₂.symm.trans h₁)

theorem separates {e : Pair W} (h : separate e) (b : Bool) :
    Function.Injective (fun a => pt b (arm e a)) := by
  rintro (_|_) (_|_) hb
  · rfl
  · exact False.elim (h b hb)
  · exact False.elim (h b hb.symm)
  · rfl

end Turaudit.Rich
