module

public import Audit.CoverLabels
public import Audit.Selector

/-! §9.3–4. From one occurring test to a simultaneous *value*
assignment for every selector, including inactive tests. No implication
from this value assignment to vertex freshness is assumed here. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Selector
open Finset Labels
open scoped Classical

variable {W V A X L : Type*} [Fintype W] {n : ℕ}

def bad (C : Comp V) (U : Bool → W → V) (T : V → V) (i : Bool) (x : W) :=
  univ.filter fun y => ¬ C true (U i x) (T (U i y)) (U i x) (T (U i y))

structure Routes (W V L : Type*) [Fintype W] (C : Comp V) where
  base : W → V
  U : Bool → W → V
  T : V → V
  diff : ∀ i x h, C false (base x) (U i x) (base h) (U i h)
  ratio : ∀ i j x y, C true (U i x) (T (U i x)) (U j y) (T (U j y))
  distinct : ∀ x, U false x ≠ U true x
  K : Bool → Partial W L
  marks : ∀ d, ∀ x, 4*(miss (K d) x).card ≤ Fintype.card W
  tag : ∀ d x y r s, (K d).good x y → (K d).good r s →
    (K d).tag x y = (K d).tag r s → C d (base x) (base y) (base r) (base s)
  S : ℕ
  large : 4*S < 100*Fintype.card W
  sparse : ∀ i x, 100*(bad C U T i x).card ≤ S

variable {C : Comp V}

def Known (R : Routes W V L C) (d : Bool) (x : Fin 4 → W) :=
  ∃ r, represents (R.K d) (x 0,x 1) r ∧ represents (R.K d) (x 2,x 3) r

theorem diagonal (R : Routes W V L C) (d : Bool) (x : W) :
    Known R d (fun _ => x) := by
  have hn : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨x⟩
  have h := R.marks d x
  have he : ∃ z, (R.K d).good x z := by
    by_contra! hf
    have hh : miss (R.K d) x = univ := by ext z;simp [miss,hf]
    rw [hh,card_univ] at h
    omega
  obtain ⟨z,hz⟩ := he
  have hrep : represents (R.K d) (x,x) (x,x) := ⟨z,z,hz,hz,hz,hz,rfl,rfl⟩
  exact ⟨(x,x),hrep,hrep⟩

theorem routes_rep (R : Routes W V L C) {d : Bool} {x : Fin 4 → W}
    (h : Known R d x) : Rep C d (R.base ∘ x) := by
  obtain ⟨⟨r,s⟩,⟨z,w,h₁,h₂,h₃,h₄,h₅,h₆⟩,⟨z',w',g₁,g₂,g₃,g₄,g₅,g₆⟩⟩ := h
  exact ⟨R.base r,R.base s,R.base z,R.base w,R.base z',R.base w',
    R.tag _ _ _ _ _ h₁ h₃ h₅,R.tag _ _ _ _ _ h₂ h₄ h₆,
    R.tag _ _ _ _ _ g₁ g₃ g₅,R.tag _ _ _ _ _ g₂ g₄ g₆⟩

theorem active_gate (R : Routes W V L C) (h x : W) (i j : Bool) :
    J C (R.base h) (R.U i h) (R.U j h) (R.base x) (R.base x) :=
  ⟨R.U i x,R.U j x,R.U i x,R.U j x,R.T (R.U i x),R.T (R.U j x),
    R.diff i x h,R.diff j x h,R.diff i x h,R.diff j x h,R.ratio i j x x,R.ratio i j x x⟩

theorem inactive_four (R : Routes W V L C) (h : W) (i : Bool) (x : Fin 4 → W) (d : Bool) :
    ∃ y : Fin 4 → W, Known R d y ∧
      ∀ t, J C (R.base h) (R.U i h) (R.U i h) (R.base (x t)) (R.base (y t)) := by
  obtain ⟨z,_,hz⟩ := Switch.inactive_value (univ : Finset W) (fun t => bad C R.U R.T i (x t))
    R.S (by rw [card_univ];exact R.large) (fun t => R.sparse i (x t))
  refine ⟨fun _ => z,diagonal R d z,?_⟩
  intro t
  refine ⟨R.U i (x t),R.U i (x t),R.U i z,R.U i z,R.T (R.U i z),R.T (R.U i z),
    R.diff i _ h,R.diff i _ h,R.diff i _ h,R.diff i _ h,R.ratio i i z z,?_⟩
  by_contra hn
  exact hz t (mem_filter.mpr ⟨mem_univ _,hn⟩)

def state (k : Fin n) (j : ℕ) := decide (k.val < j)

theorem same_side (k i : Fin n) (hn : i ≠ k) :
    state k i.val = state k (i.val+1) := by
  unfold state
  simp only [decide_eq_decide]
  omega

theorem activate (R : Routes W V L C) (D : Specs n A X) (k : Fin n) (h : W)
    (x : X → W)
    (occurs : ∀ a, D.test a=k → Known R (D.kind a) (x ∘ D.arg a)) :
    ∃ s : ℕ → V, ∃ y : A → Fin 4 → W,
      s 0 = R.U false h ∧ s n = R.U true h ∧
      (∀ a, D.test a=k → y a = x ∘ D.arg a) ∧
      Network D C (R.base h) s (R.base ∘ x) (fun a => R.base ∘ y a) := by
  let s := fun j => R.U (state k j) h
  have h0 : s 0 = R.U false h := by simp [s,state]
  have hn : s n = R.U true h := by simp [s,state,k.isLt]
  have hplan : ∀ a : A, ∃ y : Fin 4 → W, (D.test a=k → y=x ∘ D.arg a) ∧
      Known R (D.kind a) y ∧
      ∀ t, J C (R.base h) (s (D.test a).val) (s ((D.test a).val+1))
        (R.base (x (D.arg a t))) (R.base (y t)) := by
    intro a
    by_cases he : D.test a=k
    · exact ⟨_,fun _ => rfl,occurs a he,fun _ => active_gate R h _ _ _⟩
    obtain ⟨y,hy,hj⟩ := inactive_four R h (state k (D.test a).val) (x ∘ D.arg a) (D.kind a)
    refine ⟨y,fun h => (he h).elim,hy,?_⟩
    unfold s
    rw [← same_side k _ he]
    exact hj
  choose y hy hc hj using hplan
  exact ⟨s,y,h0,hn,hy,by rw [h0,hn];exact R.distinct h,fun a => routes_rep R (hc a),hj⟩

end Turaudit.Selector
