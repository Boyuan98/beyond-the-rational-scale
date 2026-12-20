module

public import Audit.CycleScoreBound
public import Audit.Ambient
public import Audit.RateRoot

/-! The starting band needs only two lower bounds. In particular, its own exponent and the exponent of its cycle count do not have to converge. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.CycleGroup
open Finset SimpleGraph Rect High Pairing Cubic Filter PowScale Real Topology
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {φ : ℕ → ℕ} {H I : ∀ i, Reln (X i)} {a d j : ℕ → ℕ} {r s κ : ℝ}

def mass (H : ∀ i, Reln (X i)) (j : ℕ → ℕ) := fun i => weight (H i) (j i)
def count (I : ∀ i, Reln (X i)) (a d : ℕ → ℕ) := fun i => (group (I i) (a i) (d i)).card

structure Race (b : Base) (J : ∀ i, SimpleGraph (X i)) (H : ∀ i, Reln (X i))
    (j : ℕ → ℕ) (I : ∀ i, Reln (X i)) (a d : ℕ → ℕ) : Prop where
  source : ∀ᶠ i in atTop, Inside (J i) (H i)
  scale : LowerRate b (wall ∘ j) (1/3)
  many : LowerRate b (mass H j) 4
  best : ∀ᶠ i in atTop, First (H i) (I i) (a i) (d i)

theorem Race.subseq (h : Race b J H j I a d) (hp : StrictMono φ) :
    Race (b.sub hp) (fun i => J (φ i)) (fun i => H (φ i)) (j ∘ φ)
      (fun i => I (φ i)) (a ∘ φ) (d ∘ φ) :=
  ⟨hp.tendsto_atTop.eventually h.source,h.scale.subseq hp,h.many.subseq hp,
    hp.tendsto_atTop.eventually h.best⟩

theorem Race.inside (h : Race b J H j I a d) : ∀ᶠ i in atTop, Inside (J i) (I i) := by
  filter_upwards [h.source,h.best] with i hi hf
  rcases hf.direction with hd|hd
  · rw [hd];exact hi
  · rw [hd];exact hi.dual

theorem Race.start (h : Race b J H j I a d) : ∀ᶠ i in atTop, 0<j i := by
  filter_upwards [(fixedUpper b 2).lt h.scale (by norm_num)] with i hi
  by_contra! hh
  simp [Function.comp_apply,Nat.eq_zero_of_le_zero hh,wall] at hi

theorem Race.nonempty (h : Race b J H j I a d) : ∀ᶠ i in atTop, 0<count I a d i := by
  filter_upwards [h.best,h.start,h.many.pos] with i hi hx hy
  exact card_pos.mpr (hi.occupied hx hy)

theorem Race.wide (h : Race b J H j I a d) (hv : Ambient hn F J b m R) :
    UpperRate b (wall ∘ a) 1 := by
  apply hv.degrees.charge (j:=2)
  filter_upwards [h.inside,hv.deg,h.nonempty] with i hi hd ho
  obtain ⟨⟨p,q⟩,ht⟩ := card_pos.mp ho
  exact wall_le hi hd (mem_group.mp ht).1

theorem Race.narrow (h : Race b J H j I a d) :
    ∀ᶠ i in atTop, (wall ∘ d) i ≤ (wall ∘ a) i :=
  h.best.mono (fun _ hi => wall_mono hi.ordered)

theorem Race.path (h : Race b J H j I a d) (hv : Ambient hn F J b m R)
    (hd : UpperRate b (wall ∘ d) s) : UpperRate b (count I a d) (s+4) := by
  have hp := (hv.size.mul (hv.degrees.pow 2)).relax (show 2+(2:ℕ)*(1:ℝ)≤4 by norm_num)
  apply (hd.mul hp).sub
  filter_upwards [h.inside,hv.deg] with i hi hx
  exact (smaller _ _ _).trans (Nat.mul_le_mul_left _ (paths_cap hi.dual hx))

end Turaudit.CycleGroup
