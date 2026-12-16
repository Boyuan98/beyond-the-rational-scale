module

public import Audit.Wire

/-! Soundness of the finite graph wiring after frame normalization.
The input is only the actual observation equations, injectivity and
nonvanishing on B, and nonvanishing of the four ratio colours. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Wire
open Selector
open scoped Classical

variable {n : ℕ} {A X E P L K : Type*} [Field K]
  {D : Specs n A X} {t : Forest X E P L} {v : Index n A X E → K}

def value (v : Index n A X E → K) (x : Pos n A X) : K :=
  v (.priv x false) + v (.priv x true)

def effect (D : Specs n A X) (v : Index n A X E → K) (w : Word n A X) : K :=
  let c := fun j => v (.colour w j)
  if kind D w then (c 1*c 3)/(c 0*c 2) else c 1-c 0+c 3-c 2

structure Reading (D : Specs n A X) (t : Forest X E P L) (v : Index n A X E → K) : Prop where
  equation : ∀ o, v (triple D t o).2.1 = act (mode D o)
    (v (triple D t o).2.2) (v (triple D t o).1)
  right : ∀ p, v (.right p) ≠ 0
  inj : Function.Injective (fun p => v (.right p))
  ratio : ∀ w, kind D w = true → ∀ j, v (.colour w j) ≠ 0

theorem telescope (d : Bool) (c : K) (a b : ℕ → K) (m : ℕ)
    (h : ∀ i, i < 2*m+1 → b i + b (i+1) = act d c (a i + a (i+1))) :
    b 0 + b (2*m+1) = act d c (a 0 + a (2*m+1)) := by
  induction m with
  | zero => exact h 0 (by decide)
  | succ m ih =>
    have h₀ := ih (fun i hi => h i (by omega))
    have h₁ := h (2*m+1) (by omega)
    have h₂ := h (2*m+2) (by omega)
    rw [show 2*(m+1)+1=2*m+2+1 by omega]
    cases d <;> simp [act] at h₀ h₁ h₂ ⊢ <;> linear_combination h₀ - h₁ + h₂

theorem Reading.steps (h : Reading D t v) (u : Use n A X) (i : Fin 999) :
    v (.path u i 4) = act (kind D (word u)) (effect D v (word u)) (v (.path u i 0)) := by
  let x := fun j => v (.path u i j)
  let c := fun j => v (.colour (word u) j)
  let d := kind D (word u)
  have h₀ : x 0 = act d (c 0) (x 1) := h.equation (.step u i 0)
  have h₁ : x 2 = act d (c 1) (x 1) := h.equation (.step u i 1)
  have h₂ : x 2 = act d (c 2) (x 3) := h.equation (.step u i 2)
  have h₃ : x 4 = act d (c 3) (x 3) := h.equation (.step u i 3)
  change x 4 = act d (if d then (c 1*c 3)/(c 0*c 2) else c 1-c 0+c 3-c 2) (x 0)
  by_cases hd : d = true
  · have a : c 0 ≠ 0 := h.ratio _ hd _
    have b : c 2 ≠ 0 := h.ratio _ hd _
    simp only [act, ite_eq_left hd] at h₀ h₁ h₂ h₃ ⊢
    field_simp
    linear_combination c 0*c 2*h₃ - c 1*c 3*h₀ + c 0*c 3*(h₁-h₂)
  · simp only [act, ite_eq_right hd] at h₀ h₁ h₂ h₃ ⊢
    linear_combination h₃ - h₀ + h₁ - h₂

theorem Reading.pair (h : Reading D t v) (u : Use n A X) (i : Fin 999) (b : Bool) :
    v (state D u i.castSucc b) + v (state D u i.succ b) = v (.path u i (if b then 4 else 0)) := by
  have e : v (.path u i (if b then 4 else 0)) =
      v (left D u i b) + v (direction D u i b) := h.equation (.coord u i b)
  rw [e]
  unfold left direction
  split
  · rfl
  · exact add_comm _ _

theorem Reading.path (h : Reading D t v) (u : Use n A X) :
    value v (target D u) = act (kind D (word u)) (effect D v (word u)) (value v (source D u)) := by
  let a := fun (b : Bool) (i : ℕ) => if hi : i < 1000 then v (state D u ⟨i,hi⟩ b) else 0
  have p : ∀ i, i < 2*499+1 → a true i + a true (i+1) =
      act (kind D (word u)) (effect D v (word u)) (a false i + a false (i+1)) := by
    intro i hi
    let j : Fin 999 := ⟨i,hi⟩
    have he := h.steps u j
    rw [← show _ = v (.path u j 4) from h.pair u j true,
      ← show _ = v (.path u j 0) from h.pair u j false] at he
    simp only [a,dite_eq_left (show i<1000 by omega),dite_eq_left (show i+1<1000 by omega)]
    exact he
  exact telescope _ _ _ _ _ p

theorem Reading.explicit (h : Reading D t v) (p : Base n A X) :
    value v (expose p) = v (.right p) := (h.equation (.explicit p)).symm

theorem Reading.reads (h : Reading D t v) : Reads D (value v) (effect D v) :=
  ⟨fun p => h.explicit p ▸ h.right p, h.path⟩

def variableValue (h : Reading D t v) (x : X) : Kˣ :=
  Units.mk0 (v (.right (.inl (.var x)))) (h.right _)

theorem Reading.actual (h : Reading D t v) (x : X) :
    h.reads.value (.var x) = variableValue h x := by
  apply Units.ext
  have he := h.explicit (.inl (.var x))
  rw [exposed_visible (by simp [privateOnly])] at he
  exact he

theorem Reading.sound (h : Reading D t v) (hn : 0 < n) :
    ∃ i : Fin n, ∀ a, D.test a=i →
      let x := fun j => variableValue h (D.arg a j)
      FieldComp K (D.kind a) (x 0) (x 1) (x 2) (x 3) := by
  let p : Base n A X := .inl (.s 0)
  let q : Base n A X := .inl (.s (Fin.last n))
  have hp : ¬ privateOnly p := by simp [p,privateOnly]
  have hq : ¬ privateOnly q := by simp [q,privateOnly]
  have ne : p ≠ q := by
    intro he
    have h₀ : (0:Fin (n+1)) = Fin.last n := Port.s.inj (Sum.inl.inj he)
    have h' := congrArg Fin.val h₀
    simp at h'
    omega
  have diff : value v (.inl p) ≠ value v (.inl q) := by
    rw [← exposed_visible hp,← exposed_visible hq,h.explicit,h.explicit]
    exact h.inj.ne ne
  obtain ⟨i,hi⟩ := h.reads.sound diff
  refine ⟨i,?_⟩
  intro a ha
  simpa only [h.actual] using hi a ha

end Turaudit.Wire
