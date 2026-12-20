module

public import Audit.FillWire

/-! Allocation of all four-link chains and all nonzero tests with globally
fresh colours. V represents the starts V₀. A final nonzero-test target
is a host index in Q and need not be in the smaller set V₀. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Wire
open Selector Finset
open scoped Classical
variable {n : ℕ} {A X E V Q : Type*}

structure Alphabet (V Q : Type*) where
  val : V → Q
  usable : Bool → Q → Q → (Fin 4 → Q) → Prop

abbrev Colours := Fin 4 × Fin 4
abbrev Check := Option (Fin 4)
abbrev Pool (n : ℕ) (A X : Type*) := (Job A × Colours) ⊕ (Hidden n A X × Check)

def paint (p : Pool n A X → Q) : Word n A X → Fin 4 → Q
  | .inl (j,i), k => p (.inl (j,i,k))
  | .inr t, k => p (.inr (t,some k))

def endpoint (p : Pool n A X → Q) (t : Hidden n A X) := p (.inr (t,none))

def code : Pool n A X → Stable n A X E
  | .inl (j,i,k) => .colour (.inl (j,i)) k
  | .inr (t,some k) => .colour (.inr t) k
  | .inr (t,none) => .right t.val

theorem code_injective : Function.Injective (code (n:=n) (A:=A) (X:=X) (E:=E)) := by
  rintro (⟨j,i,k⟩|⟨t,_|d⟩) (⟨j',i',k'⟩|⟨t',_|d'⟩) <;> simp [code,Subtype.val_inj]
  exact fun h₁ h₂ h₃ => ⟨h₁,h₂,h₃⟩

def pairs (x y z t : V) (m : Fin 3 → Bool → V) : Fin 5 → Bool → V :=
  ![fun b => if b then y else x,m 0,m 1,m 2,fun b => if b then t else z]

def which (i : Fin 4) (b : Bool) : Fin 5 := if b then i.succ else i.castSucc

variable (B : Alphabet V Q)

def chain (d : Bool) (x y z t : V) (g : Colours → Q) (m : Fin 3 → Bool → V) :=
  ∀ i : Fin 4, ∀ b : Bool, B.usable d
    (B.val (pairs x y z t m (which i b) false))
    (B.val (pairs x y z t m (which i b) true))
    (fun k => g (i,k))

def comparable (K : ℕ) : Comp V :=
  fun d x y z t => Sample.valid K (fun g => ∃ m, chain B d x y z t g m)

def enough (K : ℕ) :=
  ∀ x : V, Sample.valid K (fun g : Check → Q =>
    B.usable true (B.val x) (g none) (fun j => g (some j)))

def posVal (v : Base n A X → V) (p : Pool n A X → Q) : Pos n A X → Q
  | .inl i => B.val (v i)
  | .inr t => endpoint p t

def extend (f : Port n A X → V) (m : Job A → Fin 3 → Bool → V) :
    Base n A X → V
  | .inl p => f p
  | .inr (j,i,b) => m j i b

theorem at_link (D : Specs n A X) (f : Port n A X → V) (m : Job A → Fin 3 → Bool → V)
    (j : Job A) (i : Fin 5) (b : Bool) :
    let r := wiring D j
    extend f m (link D j i b) = pairs (f r.x) (f r.y) (f r.z) (f r.t) (m j) i b := by
  fin_cases i <;> cases b <;> rfl

def licensed (D : Specs n A X) (v : Base n A X → V) (p : Pool n A X → Q) :=
  ∀ u, B.usable (kind D (word u)) (posVal B v p (source D u))
    (posVal B v p (target D u)) (paint p (word u))

variable [Fintype A] [Fintype X] [Nonempty Q]

theorem allocate (K : ℕ) (D : Specs n A X) (f : Port n A X → V)
    (hf : Satisfies D (comparable B K) f) (supply : enough B K) (S : Finset Q)
    (size : S.card + Fintype.card (Pool n A X) ≤ K) :
    ∃ (v : Base n A X → V) (p : Pool n A X → Q), (∀ i, v (.inl i) = f i) ∧
      Function.Injective p ∧ (∀ z, p z ∉ S) ∧ licensed B D v p := by
  let P := fun j g => let r := wiring D j
    ∃ m, chain B r.kind (f r.x) (f r.y) (f r.z) (f r.t) g m
  have sz : S.card + Fintype.card (Job A) * Fintype.card Colours +
      Fintype.card (Hidden n A X) * Fintype.card Check ≤ K := by
    rw [add_assoc]
    simpa only [Pool,Fintype.card_sum,Fintype.card_prod,Colours] using size
  obtain ⟨g,hg,hi,hs⟩ := Sample.place K S P (by omega) (fun j => hf j)
  unfold P at hg
  dsimp only at hg
  choose m hm using hg
  let v := extend f m
  let R := S ∪ univ.image (Function.uncurry g)
  have hr : R.card ≤ S.card + Fintype.card (Job A) * Fintype.card Colours :=
    (card_union_le _ _).trans (Nat.add_le_add_left
      (card_image_le.trans (by rw [card_univ,Fintype.card_prod])) _)
  obtain ⟨a,ha,hj,hs'⟩ := Sample.place K R _
    (show R.card + Fintype.card (Hidden n A X) * Fintype.card Check ≤ K from by omega)
    (fun t : Hidden n A X => supply (v t.val))
  let p : Pool n A X → Q := Sum.elim (Function.uncurry g) (Function.uncurry a)
  have hip : Function.Injective p := by
    apply sum_inj hi hj
    rintro x ⟨t,k⟩ h
    exact hs' t k (mem_union_right _ (mem_image.mpr ⟨x,mem_univ _,h⟩))
  refine ⟨v,p,fun _ => rfl,hip,?_,?_⟩
  · rintro (⟨j,z⟩|⟨t,k⟩)
    · exact hs j z
    · exact fun h => hs' t k (mem_union_left _ h)
  · rintro (⟨j,i,b⟩|t)
    · change B.usable (wiring D j).kind
        (B.val (extend f m (link D j (which i b) false)))
        (B.val (extend f m (link D j (which i b) true)))
        (fun k => g j (i,k))
      rw [at_link,at_link]
      exact hm j i b
    · exact ha t

end Turaudit.Wire
