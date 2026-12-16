module

public import Audit.CompareCover

/-! For each signed difference choose any representative with its label. Reverse the representative for a negative term. A prescribed left endpoint determines the right endpoint in either direction. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}
variable {o : U} {B : Finset U} {j : ℕ} {Λ : ℝ}
open Transport FinCount

abbrev Term {U : Type} (B : Finset U) := Bool × ↥B
abbrev SumInput {U : Type} (B : Finset U) (j : ℕ) := Fin j → Term B
abbrev Chain (U : Type) (j : ℕ) := Fin j → U × U

def turn (b : Bool) (p : U × U) := if b then p.swap else p

theorem twice (b : Bool) (p : U × U) : turn b (turn b p)=p := by
  cases b <;> simp [turn]

def World.term (w : World U) (o : U) (v : Term B) :=
  w.diff (turn v.1 (v.2.val,o))

def World.sum (w : World U) (o : U) (v : SumInput B j) := ∑ i, w.term o (v i)

def usePair (f : Labels U Z) (o : U) (v : Term B) (p : U × U) :=
  f false (turn v.1 p)=f false (v.2.val,o)

theorem deterministic (hf : Proper f) {v : Term B}
    (hp : usePair f o v p) (hq : usePair f o v q) (he : p.1=q.1) : p.2=q.2 := by
  have h := Eq.trans hp (Eq.symm hq)
  rcases p with ⟨a,y⟩
  rcases q with ⟨b,z⟩
  change a=b at he
  subst b
  rcases v with ⟨_|_,i⟩
  · exact hf.left false a y z h
  · exact hf.right false a y z h

theorem value {v : Term B} (hp : usePair f o v p) :
    Cost f 1 (fun w => w.diff p=w.term o v) := by
  apply (Cost.diff (show f false (turn v.1 p)=f false (v.2.val,o) from hp)).map
  intro w h
  rcases v with ⟨_|_,i⟩
  · exact h
  · simpa [World.term,World.diff,turn] using congrArg Neg.neg h

variable [Fintype U]
def options (f : Labels U Z) (o : U) (v : Term B) :=
  (univ : Finset (U × U)).filter (usePair f o v)

theorem option_count (hu : Base f Λ o B) (v : Term B) :
    many U Λ ≤ ((options f o v).card:ℝ) := by
  apply (hu.popular _ v.2.property).trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (turn v.1) _ (Function.LeftInverse.injective (twice v.1)).injOn
  intro p hp
  have he := (FinCount.mem.mp hp).2
  exact on_filter.mpr ⟨mem_univ _,by unfold usePair;rw [twice];exact he⟩

end Turaudit.Compare
