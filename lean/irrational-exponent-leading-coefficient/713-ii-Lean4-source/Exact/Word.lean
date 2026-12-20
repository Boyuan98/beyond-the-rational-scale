module

public import Exact.Observation

/-! A word and all four links of a comparison have a single physical field value. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Matrix Vectors Boards PG Module
open scoped Classical


namespace Drawing
variable {W R : Type} [Field R] [Fintype W] {G : SimpleGraph W} {D : Drawing G R}
    {x y a b : W} {s : UnitScale} {q : ℕ} {T : Tables s G q}
    {H : PG.Axes R (Vec R)} {i : Bool} (d : D.Aligned T H)
open Transport Selector
variable {K : ℕ} {N : ℝ}



def effect (i : Bool) (c : Fin 4 → R) :=
  if i then (c 1*c 3)/(c 0*c 2) else c 1-c 0+c 3-c 2

theorem word_value (i : Bool) (c : Fin 4 → R) (x : Fin 5 → R)
    (hu : ∀ j, x (Wire.pathB j)=act i (c j) (x (Wire.pathA j)))
    (hn : i=true → ∀ j, c j≠0) :
    x 4=act i (effect i c) (x 0) := by
  have h₀ : x 0 = act i (c 0) (x 1) := hu 0
  have h₁ : x 2 = act i (c 1) (x 1) := hu 1
  have h₂ : x 2 = act i (c 2) (x 3) := hu 2
  have h₃ : x 4 = act i (c 3) (x 3) := hu 3
  cases i
  · simp only [effect,act,Bool.false_eq_true,ite_false] at h₀ h₁ h₂ h₃ ⊢
    linear_combination h₃ - h₀ + h₁ - h₂
  have a : c 0 ≠ 0 := hn rfl _
  have b : c 2 ≠ 0 := hn rfl _
  simp only [effect,act,ite_true] at h₀ h₁ h₂ h₃ ⊢
  field_simp
  linear_combination c 0*c 2*h₃ - c 1*c 3*h₀ + c 0*c 3*(h₁-h₂)

def right (D : Drawing G R) (H : PG.Axes R (Vec R)) (x : W) := PG.right H (D.v x)
def left (D : Drawing G R) (H : PG.Axes R (Vec R)) (x : W) := PG.left H (D.v x)
def read (D : Drawing G R) (H : PG.Axes R (Vec R)) (T : Tables s G q) (x : W) :=
  if x∈T.indices .B then D.right H x else D.left H x

include d

theorem Aligned.word {w : Spell W} (h : w∈words T i x y) :
    measure i (D.right H x) (D.right H y) = effect i (D.tint H i ∘ w) := by
  obtain ⟨hp,hx,hy⟩ := Transport.sound h
  let p := Transport.decode T i x y w
  have hu (j : Fin 4) : D.read H T (p (Wire.pathB j)) =
      act i (D.tint H i (w j)) (D.read H T (p (Wire.pathA j))) ∧
      (i=true → D.tint H i (w j)≠0) := by
    obtain ⟨h₁,h₂⟩ := hp.cell j
    obtain ⟨ha,hb,_⟩ := Tables.roles h₁
    have hf : p (Wire.pathA j) ∉ T.indices .B :=
      fun he => Tables.separate ha he (by decide) rfl
    rw [read,ite_eq_left hb,read,ite_eq_right hf,←h₂]
    exact d.observe h₁
  have he := word_value i (D.tint H i ∘ w) (D.read H T ∘ p)
    (fun j => (hu j).1) (fun h j => (hu j).2 h)
  have h₁ := Tables.right (T.inside hp.left)
  have h₂ := Tables.right (T.inside hp.right)
  change p 0=x at hx
  change p 4=y at hy
  change p 0∈_ at h₁
  change p 4∈_ at h₂
  rw [Function.comp_apply,Function.comp_apply,read,ite_eq_left h₂,read,ite_eq_left h₁,hx,hy] at he
  rw [hx] at h₁
  rw [he]
  cases i
  · exact add_sub_cancel_left _ _
  exact mul_div_cancel_right₀ _ (d.nz h₁)

theorem Aligned.compared {x y z t : Routing.Values T K N}
    (h : Routing.comp T K N i x y z t) :
    measure i (D.right H x.val) (D.right H y.val) =
    measure i (D.right H z.val) (D.right H t.val) := by
  obtain ⟨g,⟨m,hm⟩,_⟩ := h ∅ (by simp)
  let f (j : Fin 5) := measure i (D.right H (Wire.pairs x y z t m j false).val)
    (D.right H (Wire.pairs x y z t m j true).val)
  have he (j : Fin 4) : f j.castSucc = f j.succ :=
    (d.word (show Usable T K N i _ _ (fun l => g (j,l)) from hm j false).1).trans
      (d.word (show Usable T K N i _ _ (fun l => g (j,l)) from hm j true).1).symm
  exact (he 0).trans ((he 1).trans ((he 2).trans (he 3)))

end Drawing
end Turaudit.Exact
