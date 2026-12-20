module

public import Audit.CleanSample

/-! §11.7. An actual edge of H contains one copy of the entire attached block in F.
Take the sampling space to be the original neighbourhood, without replacement
within its listing but sampling its ordered square with replacement. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Glue
open SimpleGraph Finset
open scoped Classical
variable {P L U V W Y : Type*} [Fintype P] [Fintype L] [Fintype U] [Fintype V]

theorem piece_size (B : Block U V) {I : P → L → Prop} (e : Edge I) :
    Fintype.card (vertices B) ≤ Count B I := by
  let f : U → Point (Hub P L) (Edge I) B := put B (pins I) e
  let g : V → Line L (Edge I) V := fun j => .inr (e,j)
  have hf : Function.Injective f := put_inj B (pins I) (pins_inj I) e
  have hg : Function.Injective g := fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)
  exact Fintype.card_le_of_injective (Sum.map f g) (hf.sumMap hg)

variable [Fintype W]

abbrev samples (G : SimpleGraph W) (j : W) := ↥(G.neighborFinset j)

def failed (B : Block U V) (G : SimpleGraph W) (K : ℕ) (j x : W) : ℕ :=
  (bad B G K (fun u : samples G j => u.val) x).card

def goodEdge (B : Block U V) (G : SimpleGraph W) (K : ℕ) (j x : W) : Prop :=
  10*failed B G K j x ≤ (G.degree j)^2

theorem atom_one (G : SimpleGraph W) (j x : W) :
    (univ.filter (fun u : samples G j => u.val=x)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  exact Subtype.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

theorem sample_size (G : SimpleGraph W) (j : W) :
    Fintype.card (samples G j) = G.degree j :=
  (Fintype.card_coe _).trans (G.card_neighborFinset_eq_degree j)

theorem unmarked_free (B : Block U V) {I : P → L → Prop} (e : Edge I)
    [Fintype Y] [Nonempty W] {G : SimpleGraph W} {G' : SimpleGraph Y}
    (incl : G'.Copy G) (free : (final (triple B) I).Free G)
    (big : ∀ j, avoidSize B I < G'.degree j)
    (mass : ∀ j, 8*avoidSize B I < G.degree (incl j))
    (ok : ∀ j x, G'.Adj j x → goodEdge B G (4*avoidSize B I) (incl j) (incl x)) :
    (Inc.graph I).Free G' := by
  apply after_marks B incl (piece_size _ e) free (fun j => samples G (incl j))
    (fun _ u => u.val) (fun _ => 1)
  · intro j
    rw [card_neighborFinset_eq_degree]
    exact big j
  · exact fun _ _ => atom_one _ _ _
  · intro j
    rw [mul_one, sample_size]
    exact mass j
  · intro j x h
    rw [sample_size]
    exact ok j x h

end Turaudit.Glue
