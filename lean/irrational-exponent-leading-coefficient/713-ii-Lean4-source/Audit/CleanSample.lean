module

public import Audit.ExtendH

/-! Combine the sample-space and extension lemmas at the manuscript's
actual thresholds. G' may live on a different vertex type from G. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Glue
open SimpleGraph Finset
open scoped Classical
variable {P L U V W Y : Type*} [Fintype P] [Fintype L] [Fintype U] [Fintype V]
  (B : Block U V) {G : SimpleGraph W} {I : P → L → Prop}

def avoidSize (B : Block U V) (I : P → L → Prop) := 10*Count (triple B) I

theorem after_marks [Fintype Y] [Nonempty W] {G' : SimpleGraph Y} (incl : G'.Copy G)
    (hm : Fintype.card (vertices (triple B)) ≤ Count (triple B) I) (free : (final (triple B) I).Free G)
    (Ω : Y → Type*) [∀ y, Fintype (Ω y)]
    (X : ∀ y, Ω y → W) (d : Y → ℕ)
    (big : ∀ y, avoidSize B I < (G'.neighborFinset y).card)
    (atom : ∀ y v, (univ.filter (fun a => X y a = v)).card ≤ d y)
    (mass : ∀ y, 8*avoidSize B I*d y < Fintype.card (Ω y))
    (good : ∀ y x, G'.Adj y x →
      10*(bad B G (4*avoidSize B I) (X y) (incl x)).card ≤ (Fintype.card (Ω y))^2) :
    (Inc.graph I).Free G' := by
  have hp : 0 < Count (triple B) I :=
    Nat.lt_of_lt_of_le (by
      have : Nonempty (vertices (triple B)) := ⟨.inl ((triple B).tag 0)⟩
      exact Fintype.card_pos) hm
  apply clean (K:=avoidSize B I) incl free (by unfold avoidSize; omega)
  · intro j
    have hj := big j
    unfold avoidSize at hj
    omega
  · intro j t ht hs
    apply sample (X j) (K:=4*avoidSize B I) (by unfold avoidSize; omega) ht (atom j) (mass j)
    intro i
    obtain ⟨x,hx,he⟩ := mem_image.mp (hs i)
    have h := good j x ((G'.mem_neighborFinset _ _).mp hx)
    rw [← he]
    omega

end Turaudit.Glue
