module

public import Audit.Allocate

/-! Interface from the table and replacement estimates to the word
wiring. Its quantified variables concern a single usable word at one
pair, never the simultaneous success of multiple replacements. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Wire
open Selector Finset
open scoped Classical
variable {n : ℕ} {A X E P L V Q M : Type*}
  {D : Specs n A X} {t : Forest X E P L} {J : Q → M → Prop}
  {U : Table J} {k : Stable n A X E → Q} {y : P → Q} {r : L → M}
  {K : ℕ} {B : Alphabet V Q}

variable [Fintype A] [Fintype X]
  {O : Q → Type*} [∀ x, Fintype (O x)] {c : ∀ x, O x → Bool → Q}

def Opt (U : Table J) (m : ℕ) (O : Q → Type*) [∀ x, Fintype (O x)]
    (c : ∀ x, O x → Bool → Q) (x : Q) :=
  J x (U.fr .B) ∧ Nonempty (O x) ∧ m ≤ Fintype.card (O x) ∧
  (∀ b, Function.Injective (fun a => c x a b)) ∧
  (∀ a, Function.Injective (c x a)) ∧
  (∀ a b, J (c x a b) (U.fr (if b then .C else .A))) ∧
  ∀ a, (c x a false,x,c x a true) ∈ U.tab

structure Offers (D : Specs n A X) (t : Forest X E P L)
    (U : Table J) (K : ℕ) (B : Alphabet V Q) (O : Q → Type*) [∀ x, Fintype (O x)]
    (c : ∀ x, O x → Bool → Q) : Prop where
  starts : ∀ v, Opt U (Sample.budget (Pos n A X) (Use n A X)*(4+2*K)) O c (B.val v)
  targets : ∀ x z w, B.usable true x z w →
    Opt U (Sample.budget (Pos n A X) (Use n A X)*(4+2*K)) O c z
  colours : ∀ d x z w, B.usable d x z w → ∀ j, J (w j) (U.fr (if d then .D else .C))
  replace : ∀ (u : Use n A X) x z (k : Stable n A X E → Q),
    B.usable (kind D (word u)) x z (fun j => k (.colour (word u) j)) →
    Sample.small (Sample.budget (Pos n A X) (Use n A X))
      (fun b : O x × O z => ¬Sample.valid K (ready D t U k u (c x b.1) (c z b.2)))

variable {v : Base n A X → V} {p : Pool n A X → Q}

theorem Offers.at_pos (H : Offers D t U K B O c) (h : licensed B D v p)
    (i : Pos n A X) :
    Opt U (Sample.budget (Pos n A X) (Use n A X)*(4+2*K)) O c (posVal B v p i) := by
  rcases i with a|a
  · exact H.starts (v a)
  · exact H.targets _ _ _ (h (.inr a))

theorem Offers.at_colour (H : Offers D t U K B O c) (h : licensed B D v p)
    (w : Word n A X) (j : Fin 4) :
    J (paint p w j) (U.fr (if kind D w then .D else .C)) := by
  have ex : ∃ u, word u=w := by
    rcases w with ⟨a,i⟩|e
    · exact ⟨.inl (a,i,false),rfl⟩
    · exact ⟨.inr e,rfl⟩
  obtain ⟨u,rfl⟩ := ex
  exact H.colours _ _ _ _ (h u) j

variable [Fintype E] [Fintype P] [Fintype L] [Nonempty Q]
open SimpleGraph

theorem Offers.complete (H₀ : Offers D t U K B O c)
    (size : Fintype.card (Vertices n A X E P L) ≤ K)
    (h : licensed B D v p) (hk : Fixed D t U k y r)
    (right : ∀ i, k (.right i) = posVal B v p (expose i))
    (col : ∀ w j, k (.colour w j) = paint p w j) :
    H D t ⊑ Inc.graph J := by
  let a := posVal B v p
  have hO := H₀.at_pos h
  have : ∀ i, Nonempty (O (a i)) := fun i => (hO i).2.1
  apply fill hk K size (fun i => O (a i)) (fun i => c (a i))
    (fun i b => (hO i).2.2.2.1 b) (fun i z => (hO i).2.2.2.2.1 z)
  · intro f
    constructor
    · intro i b w hw
      have e : (if b then Frame.C else Frame.A) = w := by
        simpa [takes,mainFrame] using hw
      rw [← e]
      exact (hO i).2.2.2.2.2.1 (f i) b
    · intro i
      rw [right]
      exact (hO (expose i)).2.2.2.2.2.2 _
  · exact fun i => (hO i).2.2.1
  · intro u
    apply H₀.replace u (a (source D u)) (a (target D u)) k
    simp only [col]
    exact h u

end Turaudit.Wire
