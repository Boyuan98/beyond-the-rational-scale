module

public import Audit.StepPair

/-! Fix the local row cap and the initial cycle menus. Read all the input conditions on a pair from its two constituent steps. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Steps
open Finset SimpleGraph Pairing Cubic Rect High
open scoped Classical
variable {W : Type*} {D : Board W W} {S : Finset (Step W)} {u : Step W}
    {e : Edge W W} {g K B : ℕ} {Γ : Finset (Square W)}
    {L : W → W → Finset (W × W)}

def segment (u : Step W) : Option Bool → W
  | none => u.q.z
  | some b => row u b

def point (u : Step W) : Option Bool → W
  | none => u.c
  | some b => base u.q b

def Action (L : W → W → Finset (W × W)) (u : Step W) :=
  ∀ a, (point u a,segment u a) ∈ L u.q.v u.i

def Narrow (D : Board W W) (K : ℕ) (u : Step W) :=
  ∀ a b, a ≠ b → (D.N u.q.v ∩ D.N (segment u a) ∩ D.N (segment u b)).card ≤ K

theorem costs_of_steps (h : ∀ u ∈ S, Narrow D K u) (he : e ∈ raw S) :
    costs D K e := by
  rintro ⟨a,b⟩ j
  have hm := h _ (mem_raw.mp he b)
  cases j
  · have hc := hm (some a) none (by simp)
    simp only [segment,row_part] at hc
    exact hc
  · have hc := hm (some a) (some (!a)) (by simp)
    rw [segment,segment,row_part,row_part] at hc
    exact hc

variable [Fintype W]

structure Cyclic (D : Board W W) (Γ : Finset (Square W)) (L : W → W → Finset (W × W))
    (B g : ℕ) : Prop where
  budget : ∀ v i, (L v i).card ≤ B
  witness : ∀ v i c z, (c,z) ∈ L v i → i ∈ D.N v
  point : ∀ v i c z, (c,z) ∈ L v i → c ∈ D.N v
  chosen : ∀ v i c z, (c,z) ∈ L v i → z ∈ D.sel v
  line : ∀ v i c z, (c,z) ∈ L v i → z ∈ short D i c
  dir : ∀ v i c z, (c,z) ∈ L v i → (localRows D v c).card ≤ g
  expand : ∀ v i c z, (c,z) ∈ L v i → ∀ y ∈ D.sel v, i ∈ D.N y → c ∈ D.N y → ((v,y),i,c) ∈ Γ

omit [Fintype W] in
theorem pick (h : ∀ u ∈ S, Action L u) (he : e ∈ raw S) (a b : Bool) :
    (e.base a,e.row a b) ∈ L e.v (e.wit b) := by
  have hh := h _ (mem_raw.mp he b) (some a)
  rw [point,segment,row_part] at hh
  change (base (pole e) a,e.row a b) ∈ L e.v (e.wit b) at hh
  rw [base_part] at hh
  exact hh

omit [Fintype W] in
theorem centre (h : ∀ u ∈ S, Action L u) (he : e ∈ raw S) (b : Bool) :
    (e.c,e.z) ∈ L e.v (e.wit b) := h _ (mem_raw.mp he b) none

theorem lawful (hc : Cyclic D Γ L B g) (h : ∀ u ∈ S, Action L u) (he : e ∈ raw S) :
    Legal D e := by
  exact ⟨hc.point _ _ _ _ (centre h he false),
    fun b => hc.point _ _ _ _ (pick h he b false),
    fun b => hc.witness _ _ _ _ (centre h he b),
    hc.chosen _ _ _ _ (centre h he false),
    fun b => hc.line _ _ _ _ (centre h he b),
    fun a b => hc.chosen _ _ _ _ (pick h he a b),
    fun a b => hc.line _ _ _ _ (pick h he a b)⟩

theorem oriented (hc : Cyclic D Γ L B g) (h : ∀ u ∈ S, Action L u) (he : e ∈ raw S) :
    orient D g e := fun a => hc.dir _ _ _ _ (pick h he a false)

theorem source (hc : Cyclic D Γ L B g) (h : ∀ u ∈ S, Action L u) :
    Source D (retained S) Γ L B := by
  refine ⟨?_,hc.budget,fun _ he b => pick h (mem_filter.mp he).1 b false⟩
  intro E he y hy
  obtain ⟨hy,hi,_,hc'⟩ := mem_filter.mp hy
  exact hc.expand _ _ _ _ (centre h (mem_filter.mp he).1 false) _ hy hi hc'

end Turaudit.Steps
