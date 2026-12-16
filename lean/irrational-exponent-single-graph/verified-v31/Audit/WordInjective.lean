module

public import Audit.WordInternal

/-! Injectivity of the replacement on all 998 internal states and all 999 five-index paths. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {e f : Arrow W} {S R : Finset (Arrow W)}
variable {N b₀ ρ : ℝ}
variable {F : Arrow W → Finset W} {c : W → Fin 3}
variable {E : Time → Arrow W}

omit [Fintype W] in
theorem Circuit.state_inj (h : Circuit S E) (hc : ∀ e ∈ S, Clear e) :
    Function.Injective (fun u : Fin 998 × Bool => node E (innerTime u.1) u.2) := by
  rintro ⟨j,a⟩ ⟨l,b⟩ he
  change node E (innerTime j) a=node E (innerTime l) b at he
  by_cases ht : j=l
  · subst l
    have hu : a=b := (hc _ (h.mem (innerTime j))).apart _ he
    rw [hu]
  have hp := h.tags _ _ (inner_inj.ne ht)
  exact False.elim (Finset.disjoint_left.mp hp (in_node E _ a) (tag_mem.mpr ⟨b,he.symm⟩))

theorem Circuit.path_inj (h : Circuit S E) (hf : Family T i w S) :
    Function.Injective (fun u : Step × Fin 5 => (E u.1.castSucc).path u.2) := by
  rintro ⟨j,a⟩ ⟨l,b⟩ he
  change (E j.castSucc).path a=(E l.castSucc).path b at he
  by_cases ht : j=l
  · subst l
    have hu : a=b := (hf _ (h.mem j.castSucc)).read.distinct he
    rw [hu]
  have hp := h.labels j.castSucc l.castSucc (fun e => ht (Fin.ext (congrArg (fun t : Time => t.val) e)))
  exact False.elim (Finset.disjoint_left.mp hp (in_lab E _ a) (label_mem.mpr ⟨b,he.symm⟩))

theorem Circuit.injective (h : Circuit S E) (hf : Family T i w S)
    (hc : ∀ e ∈ S, Clear e) (hp : Painted S F c) : Function.Injective (fill E) := by
  have ht : fill E = Sum.elim
      (fun u : Fin 998 × Bool => node E (innerTime u.1) u.2)
      (fun u : Step × Fin 5 => (E u.1.castSucc).path u.2) := by
    funext z
    rcases z with ⟨_,_⟩|⟨_,_⟩ <;> rfl
  rw [ht]
  apply Wire.sum_inj (h.state_inj hc) (h.path_inj hf)
  rintro ⟨j,a⟩ ⟨l,b⟩ he
  have hu := hp.separate (h.mem (innerTime j)) (h.mem l.castSucc)
  exact Finset.disjoint_left.mp hu (in_end E _ a) (label_mem.mpr ⟨b,he.symm⟩)

end Turaudit.Transport
