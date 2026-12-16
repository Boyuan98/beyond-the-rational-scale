module

public import Audit.WordInjective

/-! Use the same abstract replacement for every syntactic use of a word. A failed pair of states carries a particular finite blocker. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {e f : Arrow W} {S R : Finset (Arrow W)}
variable {N b₀ ρ : ℝ}
variable {F : Arrow W → Finset W} {c : W → Fin 3}
variable {E : Time → Arrow W}

def Repair (T : Tables s G q) (i : Bool) (w : Spell W) (a : Bool → Node W) (g : Wire.Piece → W) :=
  ∃ (R : Finset (Arrow W)) (E : Time → Arrow W), Circuit R E ∧ Family T i w R ∧
    (E 999).state=a ∧ fill E=g

def Blocked (T : Tables s G q) (i : Bool) (w : Spell W) (K : ℕ) (e : Arrow W) :=
  ¬ Sample.valid K (Repair T i w e.state)

def stops (T : Tables s G q) (i : Bool) (w : Spell W) (e : Arrow W) (B : Finset W) :=
  ∀ g, Repair T i w e.state g → Function.Injective g → ∃ z, g z∈B

theorem Blocked.witness (h : Blocked T i w K e) :
    ∃ B : Finset W, B.card ≤ K ∧ stops T i w e B := by
  unfold Blocked Sample.valid at h
  push Not at h
  exact h

theorem no_circuit (hf : Family T i w S) (hc : ∀ e ∈ S, Clear e)
    (hb : ∀ e ∈ S, stops T i w e (F e)) (hp : Painted S F c) :
    ¬ Darts.Loop (net W) S 1000 := by
  intro hl
  obtain ⟨E,hE⟩ := orient hl
  have hr : Repair T i w (E 999).state (fill E) := ⟨S,E,hE,hf,rfl,rfl⟩
  obtain ⟨z,hz⟩ := hb _ (hE.mem 999) (fill E) hr (hE.injective hf hc hp)
  exact hE.dodge hp z hz

theorem no_subcircuit (hf : Family T i w S) (hc : ∀ e ∈ S, Clear e)
    (hb : ∀ e ∈ S, stops T i w e (F e)) (hp : Painted S F c)
    (hr : R ⊆ S) : ¬ Darts.Loop (net W) R 1000 :=
  no_circuit (hf.sub hr) (fun e he => hc e (hr he)) (F:=F) (fun e he => hb e (hr he))
    (c:=c) (fun e he => hp e (hr he))

end Turaudit.Transport
