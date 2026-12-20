module

public import Audit.LevelFixed
public import Mathlib.Combinatorics.Pigeonhole
public import Audit.ProjectFormula

/-! Abundance by averaging over all common levels, with exact integer size. This alternative model class must be fixed before the forbidden graph is chosen. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Level
open Finset PlaneModel QE
open scoped Classical
variable {k : ℕ} [NeZero k]

def same (f : System k) (c : ℕ) : Condition k :=
  fun T S => c<ringChar T.K ∧ ∃ t : Fin 117 → T.K,
    ∀ p∈S, score f (twist (Outer.rot T) p)=t

omit [NeZero k] in
theorem high (f : System k) {c p : ℕ} (hc : p≤c) :
    Project.High (same f c) p := fun _ _ h => hc.trans_lt h.1

theorem count (f : System k) (T : Tower k) :
    ∃ (t : Fin 117 → T.K) (S : Finset (T.K × T.K)),
      Fintype.card T.a.L ^ (2*k-117) ≤ S.card ∧
      ∀ p∈S, score f (twist (Outer.rot T) p)=t := by
  choose t ht using fun p => base f T p
  have h : Fintype.card (Fin 117 → T.a.L)*Fintype.card T.a.L^(2*k-117)≤
      Fintype.card (T.K × T.K) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,T.card,←pow_add,
      ←pow_add,Nat.add_sub_of_le (by have := T.wide;omega),two_mul]
  obtain ⟨y,hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card t h
  refine ⟨algebraMap T.a.L T.K ∘ y,_,hy,?_⟩
  intro p hp
  have he := (mem_filter.mp hp).2
  rw [←he]
  exact funext fun i => (ht p i).symm

theorem abundant (f : System k) (c : ℕ) : Abundant (same f c) c := by
  intro T p _ hp h
  let : CharP T.K p := charP_of_injective_algebraMap (algebraMap T.a.L T.K).injective p
  obtain ⟨t,S,hs,ht⟩ := count f T
  exact ⟨S,by omega,fun _ hP => ⟨(ringChar.eq T.K p).symm ▸ hp,t,fun x hx => ht x (hP hx)⟩⟩

end Turaudit.Level
