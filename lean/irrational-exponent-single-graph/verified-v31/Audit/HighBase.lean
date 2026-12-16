module

public import Audit.RichSetup

/-! Map actual ordered pairs of steps to the triples obtained by reversing the roles in §14.4. F_v counts every selected row, including rows that do not yield a coloured step. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.High
open Finset SimpleGraph Pairing Cubic Rect
open scoped Classical
variable {W : Type*} {D : Board W W} {G : SimpleGraph W} {T : Finset (Edge W W)}
    {q : Colour.Tuple W W} {e : Edge W W} {n K H : ℕ} {hn : R0.Legal n}

abbrev Stamp (W : Type*) := W × Tri W
abbrev Square (W : Type*) := (W × W) × (W × W)
def revTrip (e : Edge W W) : Tri W := (e.wit false,e.wit true,e.c)
def pole (e : Edge W W) : Colour.Tuple W W := ⟨e.v,e.z,e.base false,e.base true⟩
def stamp (e : Edge W W) : Stamp W := (e.v,revTrip e)
def through (D : Board W W) (a : Stamp W) :=
  hits D (a.1,a.2.1,a.2.2.2) a.2.2.1
def square (a : Stamp W) (z : W) : Square W := ((a.1,z),(a.2.1,a.2.2.2))
def busy (D : Board W W) (H : ℕ) (e : Edge W W) := ¬Truncated D H e

def stopped (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (e : Edge W W) :=
  ¬Glue.Available (Glue.small hn) G K (vec (revTrip e)) ∧ e.z ∈ block hn G K (revTrip e)

def classOf (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (b : Bool) (e : Edge W W) :=
  Rich.kind hn G K e.z b (revTrip e)

theorem busy_gt (h : busy D H e) : H < (through D (stamp e)).card := lt_of_not_ge h

theorem on_common [Fintype W] (h : Legal D e) : e.z ∈ through D (stamp e) := by
  have h₁ := on_short D (h.common false)
  have h₂ := on_short D (h.common true)
  exact mem_filter.mpr ⟨h.z,h₁.1,h₂.1,h₁.2.1⟩

theorem all_cases [Fintype W] (h : Legal D e) (hg : Inside G (tableOf D))
    (hi : ∀ v, ∀ a ∈ D.N v, ∀ b ∈ D.N v, ¬G.Adj a b)
    (ht : distinct (revTrip e)) :
    stopped hn G K e ∨ classOf hn G K true e ∨ classOf hn G K false e := by
  by_cases ha : Glue.Available (Glue.small hn) G K (vec (revTrip e))
  · exact .inr (.inl ha)
  by_cases hb : e.z ∈ block hn G K (revTrip e)
  · exact .inl ⟨ha,hb⟩
  have hu : ∀ i, vec (revTrip e) i ∈ D.N e.v := by
    intro i
    fin_cases i
    · exact h.wit false
    · exact h.wit true
    · exact h.c
  exact .inr (.inr (show Rich.Root hn G K e.z (revTrip e) from
    ⟨ht,fun i j => hi _ _ (hu i) _ (hu j),ha,hb,
      (hg.adj _ _ (on_short D (h.common false)).2.1).symm⟩))

structure Source (D : Board W W) (T : Finset (Edge W W)) (Γ : Finset (Square W))
    (L : W → W → Finset (W × W)) (B : ℕ) : Prop where
  cycles : ∀ e ∈ T, ∀ z ∈ through D (stamp e), square (stamp e) z ∈ Γ
  count : ∀ v i, (L v i).card ≤ B
  pick : ∀ e ∈ T, ∀ b, (e.base b,e.row b false) ∈ L e.v (e.wit false)

end Turaudit.High
