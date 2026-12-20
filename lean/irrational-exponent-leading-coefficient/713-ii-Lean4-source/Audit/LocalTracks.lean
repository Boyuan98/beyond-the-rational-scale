module

public import Audit.LocalScale
public import Audit.FieldRatio

/-! Recover a tracked image from two differences and verify its uniqueness and compatibility with field operations using only joint local tests. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Local
open Finset Symbols
open scoped Classical
variable {Ω : Type*} {Γ : Set (Ω → Prop)} {u v b : ℕ}
    {L : Type} [Field L] {K : Ω → Type} [∀ ω, Field (K ω)]
    {θ : ∀ ω, L → K ω} {σ : ∀ ω, K ω ≃+* K ω}
variable {x y a c : L} (g : Fields Γ θ)

def Tracks (Γ : Set (Ω → Prop)) (θ : ∀ ω, L → K ω)
    (σ : ∀ ω, K ω ≃+* K ω) (u : ℕ) (x y : L) :=
  Witness Γ u (fun ω => σ ω (θ ω x)=θ ω y)

include g

theorem Tracks.unique (h : Tracks Γ θ σ u x y) (h' : Tracks Γ θ σ v x c)
    (hc : Cons Γ b) (hb : u+v+1≤b) : y=c :=
  g.reflect hc ((Witness.both h h').map fun _ hh => hh.1.symm.trans hh.2) hb

theorem Tracks.add (h : Tracks Γ θ σ u x y) (h' : Tracks Γ θ σ v a c) :
    Tracks Γ θ σ (u+v+(1+1)) (x+a) (y+c) := by
  apply ((Witness.both h h').both ((g.add x a).both (g.add y c))).map
  intro ω hw
  rw [hw.2.1,hw.2.2,map_add,hw.1.1,hw.1.2]

theorem Tracks.mul (h : Tracks Γ θ σ u x y) (h' : Tracks Γ θ σ v a c) :
    Tracks Γ θ σ (u+v+(1+1)) (x*a) (y*c) := by
  apply ((Witness.both h h').both ((g.mul x a).both (g.mul y c))).map
  intro ω hw
  rw [hw.2.1,hw.2.2,map_mul,hw.1.1,hw.1.2]

theorem Tracks.sub (h : Tracks Γ θ σ u x y) (h' : Tracks Γ θ σ v a c) :
    Tracks Γ θ σ (u+v+(1+1)) (x-a) (y-c) := by
  apply ((Witness.both h h').both ((g.sub x a).both (g.sub y c))).map
  intro ω hw
  rw [hw.2.1,hw.2.2,map_sub,hw.1.1,hw.1.2]

theorem Tracks.div (h : Tracks Γ θ σ u x y) (h' : Tracks Γ θ σ v a c) :
    Tracks Γ θ σ (u+v+(5+5)) (x/a) (y/c) := by
  apply ((Witness.both h h').both ((g.div x a).both (g.div y c))).map
  intro ω hw
  rw [hw.2.1,hw.2.2,map_div₀,hw.1.1,hw.1.2]

theorem Tracks.preimage (h : Tracks Γ θ σ u x y) (h' : Tracks Γ θ σ v a y)
    (hc : Cons Γ b) (hb : u+v+1≤b) : x=a :=
  g.reflect hc ((Witness.both h h').map fun ω hh =>
    (σ ω).injective (hh.1.trans hh.2.symm)) hb

end Turaudit.Local
