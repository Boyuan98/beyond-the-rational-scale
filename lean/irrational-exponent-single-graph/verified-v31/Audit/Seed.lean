module

public import Audit.Offers

/-! Initially occupied indices and extension by the globally fresh
word-colour and nonzero-test choices. -/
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

def delay : Stable n A X E → Option (Pool n A X)
  | .right z => if h : privateOnly z then some (.inr (⟨z,h⟩,none)) else none
  | .colour (.inl (j,i)) a => some (.inl (j,i,a))
  | .colour (.inr t) a => some (.inr (t,some a))
  | _ => none

def initial : Set (Stable n A X E) := { s | delay s = none }

theorem delay_code {s : Stable n A X E} {z : Pool n A X} (h : delay s = some z) :
    code z = s := by
  rcases s with _|_|_|p|⟨e,b⟩|⟨⟨j,i⟩|t,a⟩
  all_goals simp [delay] at h
  · obtain ⟨_,rfl⟩ := h
    rfl
  all_goals cases h; rfl

def join (k : Stable n A X E → Q) (p : Pool n A X → Q) (s : Stable n A X E) : Q :=
  match delay s with
  | some z => p z
  | none => k s

theorem join_code (p : Pool n A X → Q) (z : Pool n A X) :
    join k p (code z) = p z := by
  rcases z with ⟨j,i,a⟩|⟨t,_|b⟩
  · rfl
  · simp [join,delay,code,t.property]
  · rfl

theorem join_colour (p : Pool n A X → Q) (w : Word n A X) (j : Fin 4) :
    join k p (.colour w j)=paint p w j := by
  rcases w with ⟨a,i⟩|t <;> rfl

theorem join_leaf (p : Pool n A X → Q) (e : E) (b : Bool) :
    leafImage t (join k p) e b = leafImage t k e b := by
  cases b <;> simp [leafImage,join,delay,privateOnly]

theorem join_right {v : Base n A X → V} (p : Pool n A X → Q)
    (h : ∀ i, ¬ privateOnly i → k (.right i)=B.val (v i))
    (i : Base n A X) :
    join k p (.right i) = posVal B v p (expose i) := by
  by_cases e : privateOnly i
  · simp [join,delay,e,expose,posVal,endpoint]
  · rw [exposed_visible e]
    simp [join,delay,e,posVal,h i e]

structure Seed (D : Specs n A X) (t : Forest X E P L) (U : Table J)
    (k : Stable n A X E → Q) (y : P → Q) (r : L → M) : Prop where
  inj : Set.InjOn k initial
  yinj : Function.Injective y
  rinj : Function.Injective r
  apart : ∀ i ∈ initial, ∀ j, k i ≠ y j
  off : ∀ f j, U.fr f ≠ r j
  frame : ∀ i ∈ initial, ∀ f, takes D (stable i) f → J (k i) (U.fr f)
  valid : ∀ e b, leafImage t k e b ∈ U.tab
  leaf : ∀ e b j, U.line (leafImage t k e b) ≠ r j
  root : ∀ e a, t.root e = some a → J (y a) (U.line (leafImage t k e false))
  parent : ∀ a j, t.parent a = some j → J (y a) (r j)

variable {v : Base n A X → V} {p : Pool n A X → Q}

theorem Seed.fixed (h : Seed D t U k y r)
    (hp : Function.Injective p) (hk : ∀ z s, p z ≠ k s) (hy : ∀ z a, p z ≠ y a)
    (hb : ∀ t : Hidden n A X, J (endpoint p t) (U.fr .B))
    (hc : ∀ w j, J (paint p w j) (U.fr (if kind D w then .D else .C))) :
    Fixed D t U (join k p) y r := by
  refine ⟨?_,h.yinj,h.rinj,?_,h.off,?_,?_,?_,?_,h.parent⟩
  · intro s t' e
    unfold join at e
    cases hs : delay s <;> cases ht : delay t' <;> rw [hs,ht] at e
    · exact h.inj hs ht e
    · exact False.elim (hk _ _ e.symm)
    · exact False.elim (hk _ _ e)
    · exact (delay_code hs).symm.trans ((congrArg code (hp e)).trans (delay_code ht))
  · intro s a
    unfold join
    cases hs : delay s
    · exact h.apart s hs a
    · exact hy _ a
  · intro s f hf
    cases hs : delay s with
    | none =>
      rw [join,hs]
      exact h.frame s hs f hf
    | some z =>
      rw [← delay_code hs] at hf ⊢
      rw [join_code]
      rcases z with ⟨j,i,a⟩|⟨t',_|b⟩
      · have he : (if kind D (.inl (j,i)) then Frame.D else Frame.C) = f := by
          simpa [takes,stable,code,mainFrame] using hf
        rw [← he]
        exact hc (.inl (j,i)) a
      · have he : Frame.B=f := by simpa [takes,stable,code,mainFrame] using hf
        rw [← he]
        exact hb t'
      · have he : (if kind D (.inr t') then Frame.D else Frame.C) = f := by
          simpa [takes,stable,code,mainFrame] using hf
        rw [← he]
        exact hc (.inr t') b
  · intro e b
    rw [join_leaf]
    exact h.valid e b
  · intro e b j
    rw [join_leaf]
    exact h.leaf e b j
  · intro e a ha
    rw [join_leaf]
    exact h.root e a ha

end Turaudit.Wire
