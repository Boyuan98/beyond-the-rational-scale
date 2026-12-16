module

public import Audit.GlueConnected
public import Audit.R0Plane
public import Mathlib.Tactic.Module

/-! R₁ is a three-fold gluing with the same last two terminals.
All propagation here is in three-dimensional vector spaces. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Glue
open PG Module
open scoped Classical
variable {P L U V E K W : Type*} [Field K] [AddCommGroup W] [Module K W]

def Forces (B : Block U V) (K W : Type*) [Field K] [AddCommGroup W] [Module K W] :=
  ∀ r : Reps K W U V, finrank K W=3 → (∀ x j, B.inc x j → onLine r x j) →
    ∃ a b : K, r.pt (B.tag 2) = a • r.pt (B.tag 0) + b • r.pt (B.tag 1)

def small {n : ℕ} (hn : R0.Legal n) : Block (R0.Pt n) (R0.Ln n) :=
  ⟨R0.inc,R0.tag,R0.tag_injective hn,R0.linear hn,R0.tagged hn,
    R0.connected hn,R0.hex hn⟩

theorem small_forces [FiniteDimensional K W] {n : ℕ} (hn : R0.Legal n) :
    Forces (small hn) K W :=
  fun r dim hit => (show R0.Real r from ⟨hn,dim,hit⟩).collinear

variable (B : Block U V)

theorem Forces.restrict (h : Forces B K W) (J : P → L → Prop) (a : E → Fin 3 → P)
    (ha : ∀ e, Function.Injective (a e)) (r : Reps K W (Point P E B) (Line L E V))
    (dim : finrank K W=3) (hon : ∀ x j, inc B J a x j → onLine r x j)
    (e : E) :
    ∃ u v : K, r.pt (.inl (a e 2)) = u • r.pt (.inl (a e 0)) + v • r.pt (.inl (a e 1)) := by
  let r₁ := r.restrict (put B a e) (line e) (put_inj B a ha e) (line_inj e)
  have hi : ∀ x j, B.inc x j → onLine r₁ x j := fun x j hx => hon _ _ (hit B J a e x j hx)
  rw [← put_tag B a e 2,← put_tag B a e 0,← put_tag B a e 1]
  exact h r₁ dim hi

abbrev Ends := Fin 3 ⊕ Bool
def arms (i : Fin 3) : Fin 3 → Ends := ![.inl i,.inr false,.inr true]
def noLines (_ : Ends) (_ : Empty) := False

theorem arms_inj (i : Fin 3) : Function.Injective (arms i) := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [arms]

def three : Fin 3 → Point Ends (Fin 3) B := fun i => .inl (.inl i)

def triple : Block (Point Ends (Fin 3) B) (Line Empty (Fin 3) V) where
  inc := inc B noLines arms
  tag := three B
  distinct := fun _ _ h => Sum.inl.inj (Sum.inl.inj h)
  linear := linear B noLines arms (by intro x y j; cases j) arms_inj
  one := by
    rintro i j (l|⟨e,l⟩) hi hj
    · cases l
    exact Sum.inl.inj (only_base B noLines arms hi hj)
  conn := by
    apply connected B noLines arms arms_inj (.inr false)
    · rintro (i|b)
      · exact travel B noLines arms arms_inj i 1 0
      · cases b
        · exact .rfl
        · exact travel B noLines arms arms_inj 0 1 2
    · intro j
      cases j
  hex := hex B noLines arms arms_inj 0

theorem through_three (r : Reps K W P L) (p : Fin 3 → P) (inj : Function.Injective p)
    (u w : P) (ne : w≠u) (h : ∀ i, ∃ a b : K, r.pt w = a • r.pt (p i) + b • r.pt u) :
    ∃ a b : K, r.pt (p 2) = a • r.pt (p 0) + b • r.pt (p 1) := by
  choose a b he using h
  have nz (i : Fin 3) : a i ≠ 0 := by
    intro hz
    apply ne (r.pt_inj _ _ (b i) _)
    simpa [hz] using he i
  have diff : b 1 - b 0 ≠ 0 := by
    intro eq
    have hb := sub_eq_zero.mp eq
    have hv : a 0 • r.pt (p 0) + (-a 1) • r.pt (p 1) = 0 := by
      have h1 := he 1
      rw [hb] at h1
      linear_combination (norm := module) h1 - he 0
    exact nz 0 (independent2 r (inj.ne (by decide : (0:Fin 3) ≠ 1)) hv).1
  let d := a 2*(b 1-b 0)
  have hd : d ≠ 0 := mul_ne_zero (nz 2) diff
  refine ⟨(a 0*(b 1-b 2))/d,(a 1*(b 2-b 0))/d,?_⟩
  apply smul_right_injective _ hd
  dsimp only
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hd,mul_div_cancel₀ _ hd]
  unfold d
  linear_combination (norm := module)
    (b 1-b 2) • he 0 + (b 2-b 0) • he 1 - (b 1-b 0) • he 2

theorem triple_forces (h : Forces B K W) : Forces (triple B) K W := by
  intro r dim hon
  apply through_three r (three B) (triple B).distinct (.inl (.inr false)) (.inl (.inr true))
    (by simp)
  intro i
  exact Forces.restrict B h noLines arms arms_inj r dim hon i

end Turaudit.Glue
