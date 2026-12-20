module

public import Audit.StepFinish

/-! Local losses for three independent choices. A blocking set can depend on the entire ordered row triple, but not on the base points used to realise the rows. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pick
open Finset SimpleGraph Cubic Rect
open scoped Classical
variable {Ω W : Type*} [Fintype Ω] {G : SimpleGraph W} {x y : Ω → W} {d g K : ℕ}
    {F : Tri W → Finset W}

def rowTriple (x : Ω → W) (p : Tri Ω) : Tri W := (x p.1,x p.2.1,x p.2.2)
def rot (p : Tri Ω) : Tri Ω := (p.2.1,p.2.2,p.1)
def back (p : Tri Ω) : Tri Ω := (p.2.2,p.1,p.2.1)

def clash (x y : Ω → W) (F : Tri W → Finset W) (p : Tri Ω) :=
  x p.1=x p.2.1 ∨ y p.1=y p.2.1 ∨ y p.1 ∈ F (rowTriple x p)

def fee (d g K : ℕ) := 2*d+g*K

theorem blocked (h : Glue.Incidences G x y d)
    (hg : (univ.image x).card ≤ g) (A : W → Finset W) (hk : ∀ u, (A u).card≤K) :
    (univ.filter fun a => y a ∈ A (x a)).card ≤ g*K := by
  apply le_trans _ (Nat.mul_le_mul_right _ hg)
  apply FinCount.upper (f:=x) (fun a _ => mem_image_of_mem _ (mem_univ a))
  intro u _
  apply le_trans _ (hk u)
  apply card_le_card_of_injOn y
  · intro a ha
    obtain ⟨ha,he⟩ := FinCount.mem.mp ha
    rw [← he]
    exact (mem_filter.mp ha).2
  · intro a ha b hb he
    exact h.inj (Prod.ext ((FinCount.mem.mp ha).2.trans (FinCount.mem.mp hb).2.symm) he)

theorem cost_at (h : Glue.Incidences G x y d) (hg : (univ.image x).card ≤ g)
    (hk : ∀ u, (F u).card ≤ K) (b c : Ω) :
    (univ.filter fun a => clash x y F (a,b,c)).card ≤ fee d g K := by
  let A := univ.filter fun a => x a=x b
  let B := univ.filter fun a => y a=y b
  let C := univ.filter fun a => y a ∈ F (x a,x b,x c)
  have hs : (univ.filter fun a => clash x y F (a,b,c)) ⊆ A ∪ B ∪ C := by
    intro a ha
    rcases (mem_filter.mp ha).2 with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ a,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ a,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ a,h⟩)
  have hc : C.card ≤ g*K := blocked h hg (fun u => F (u,x b,x c)) (fun _ => hk _)
  have ha : A.card ≤ d := h.atom (x b)
  have hb : B.card ≤ d := h.line (y b)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  have hi := card_union_le A B
  unfold fee
  omega

theorem cost (h : Glue.Incidences G x y d) (hg : (univ.image x).card ≤ g)
    (hk : ∀ u, (F u).card ≤ K) :
    (univ.filter (clash x y F)).card ≤ (Fintype.card Ω)^2*fee d g K := by
  rw [← show Fintype.card (Ω × Ω)=(Fintype.card Ω)^2 by simp [sq],← card_univ]
  apply FinCount.upper (f:=Prod.snd) (fun _ _ => mem_univ _)
  rintro ⟨b,c⟩ _
  apply le_trans _ (cost_at h hg hk b c)
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨a,t⟩ ha
    obtain ⟨h₁,(h₂ : t=(b,c))⟩ := FinCount.mem.mp ha
    subst t
    exact mem_filter.mpr ⟨mem_univ a,(mem_filter.mp h₁).2⟩
  · exact fun _ hu _ hv he => Prod.ext he ((FinCount.mem.mp hu).2.trans (FinCount.mem.mp hv).2.symm)

end Turaudit.Pick
