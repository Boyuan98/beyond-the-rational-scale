module

public import Audit.RouteLabels

/-! The routes, their explicit start set, and a total labelling are chosen before any occurring test or assignment is specified. Equal labels suffice even for repeated variables. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Routing
open Selector Finset Transport Matching Boards Real Filter
open scoped Classical
variable {N v a b c d : ℝ} {V : Type*} [Fintype V] {C : Comp V}

structure Plan {A : Type*} (C : Comp A) (N : ℝ) where
  W : Finset A
  R : Routes (↥W) A (Palette N) C
  f : Bool → (↥W × ↥W) → Names N
  proper : Proper W R
  big : finalSize N ≤ (W.card:ℝ)
  meaning : Meaning R f

theorem Large.plan (h : Large N) (h₁ : low N/2 ≤ (Fintype.card V:ℝ))
    (h₂ : (Fintype.card V:ℝ) ≤ high N) (hc : Complete C N) : Nonempty (Plan C N) := by
  obtain ⟨B,R,hr,hb⟩ := h.routes h₁ h₂ hc
  obtain ⟨f,hf⟩ := h.labelling hb R
  exact ⟨⟨B,R,f,hr,hb,hf⟩⟩

theorem name_size (h : Large N) : (Fintype.card (Names N):ℝ) ≤ labelSize N := by
  rw [Fintype.card_fin]
  exact Nat.floor_le (show 0 ≤ labelSize N from rpow_nonneg h.pos.le _)

variable {A X : Type*} {d : ℕ}

def Recorded (p : Plan C N) (D : Specs d A X) (i : Fin d) (x : X → ↥p.W) :=
  ∀ a, D.test a=i → p.f (D.kind a) (x (D.arg a 0),x (D.arg a 1)) =
    p.f (D.kind a) (x (D.arg a 2),x (D.arg a 3))

omit [Fintype V] in
theorem recorded_known {p : Plan C N} {D : Specs d A X} {i : Fin d} {x : X → ↥p.W}
    (h : Recorded p D i x) : ∀ a, D.test a=i → Known p.R (D.kind a) (x ∘ D.arg a) :=
  fun a ha => p.meaning _ _ (h a ha)

omit [Fintype V] in
theorem recorded_activate {p : Plan C N} {D : Specs d A X} {i : Fin d} {x : X → ↥p.W}
    (h : Recorded p D i x) (z : ↥p.W) :
    ∃ s : ℕ → V, ∃ y : A → Fin 4 → ↥p.W,
      s 0=p.R.U false z ∧ s d=p.R.U true z ∧
      (∀ a, D.test a=i → y a = x ∘ D.arg a) ∧
      Network D C (p.R.base z) s (p.R.base ∘ x) (fun a => p.R.base ∘ y a) :=
  activate p.R D i z x (recorded_known h)

end Turaudit.Routing
