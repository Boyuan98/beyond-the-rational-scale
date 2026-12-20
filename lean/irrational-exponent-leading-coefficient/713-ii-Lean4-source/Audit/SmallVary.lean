module

public import Audit.SmallSlices

/-! The same conditional count works with a fixed opposite arm, a prescribed label at the state or a forbidden equality between arms. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
variable {Y : Type*} {x : E → Y}

theorem arms {t : E} (hp : p t ∈ FinCount.twins L Low.Step.z) (k : Bool) : arm p k t ∈ L := by
  obtain ⟨⟨ha,hb⟩,_⟩ := FinCount.twins_mem.mp hp
  cases k
  · exact ha
  · exact hb

def Given {Z : Type*} (T : Finset E) (x : E → Y) (f : E → Z) :=
  ∀ e ∈ T, ∀ t ∈ T, x e=x t → f e=f t

structure Vary (S : Finset E) (p : E → Twin W) (b k : Bool) (x : E → Y) (H : ℕ) : Prop where
  many : Many S x H
  opposite : Given S x (arm p (!k))
  fixed : Given S x (joint b ∘ arm p k)
  recover : ∀ e ∈ S, ∀ t ∈ S, x e=x t → arm p k e=arm p k t → e=t

theorem Vary.state (h : Vary S p b k x H) : Given S x (atSide p b) := by
  intro e he t ht hx
  have hh := congrArg (row b) (h.opposite e he t ht hx)
  have hg := congrArg Prod.snd (h.fixed e he t ht hx)
  cases k
  · exact Prod.ext hg hh
  · exact Prod.ext hh hg

theorem Vary.rate (h : Vary S p b k x H) (sh : Shape L D)
    (hp : ∀ t ∈ S, p t ∈ FinCount.twins L Low.Step.z) (ht : T ⊆ S)
    (hH : 0<H) (hu : Given T x (witness p k) ∨ Given T x (other p b k)) :
    T.card ≤ S.card*D/H := by
  apply (Nat.le_div_iff_mul_le hH).mpr
  apply h.many.ratio ht
  apply Few.of_used
  intro e he
  let Z := FinCount.slice T x (x e)
  let y := other p b k
  have hy : Set.InjOn y Z := by
    intro u hu v hv he
    obtain ⟨hu',hu''⟩ := FinCount.mem.mp hu
    obtain ⟨hv',hv''⟩ := FinCount.mem.mp hv
    have hx := hu''.trans hv''.symm
    have hz := h.fixed _ (ht hu') _ (ht hv') hx
    exact h.recover _ (ht hu') _ (ht hv') hx (sh.eq (b:=b) (arms (hp _ (ht hu')) _)
      (arms (hp _ (ht hv')) _) (congrArg Prod.fst hz) (congrArg Prod.snd hz) he)
  rcases hu with hu|hu
  · obtain ⟨A,ha,hc⟩ := sh.choices (witness p k e) (some (!b))
    apply le_trans _ ha
    apply card_le_card_of_injOn y _ hy
    intro t ht'
    obtain ⟨hx,he'⟩ := FinCount.mem.mp ht'
    exact hc _ (arms (hp _ (ht hx)) _) (hu _ hx _ he he')
  · have hh : ({y e} : Finset W).card ≤ D := by rw [card_singleton];exact sh.pos
    apply le_trans _ hh
    apply card_le_card_of_injOn y _ hy
    intro t ht'
    obtain ⟨hx,he'⟩ := FinCount.mem.mp ht'
    exact mem_singleton.mpr (hu _ hx _ he he')

end Turaudit.Small
