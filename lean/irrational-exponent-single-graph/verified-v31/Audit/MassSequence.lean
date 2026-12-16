module

public import Audit.MassScales

/-! Assembly of a physical counterexample sequence at N equal to the square root of the original order. Its walk length remains exactly twice the parameter. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Mass
open Finset SimpleGraph Rect Cubic Filter PowScale Real Topology
open scoped Classical
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {a k v : ℕ → ℕ}
    {ha : ∀ i, R0.Legal (a i)} {F : ∀ i, E i → Y i → Prop}
    {G : ∀ i, SimpleGraph (Fin (v i))} {b : Base}

theorem no_sequence (hk : Tendsto k atTop atTop)
    (hi : ∀ i, Instance (ha i) (F i) (k i) (v i) (G i)) : False := by
  let b : Base := ⟨fun i => Real.sqrt (v i),growing hk hi⟩
  let m := fun i => k i - 1
  let R := fun i => Cap.cap (v i) (degreePower (k i))
  obtain ⟨he,hd⟩ := parameters hk
  have hkm (i : ℕ) : m i + 1 = k i := Nat.sub_add_cancel (by have := (hi i).positive;omega)
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 (fun s => ?_)
    filter_upwards [hk.eventually (eventually_ge_atTop (s+1))] with i hx
    have := hkm i
    omega
  have ht : Darts.Length b m := by
    refine ⟨hm,max_eta he (fun _ => Nat.cast_nonneg _) ?_⟩
    intro i
    rw [hkm]
    exact (hi i).walk
  have hv : Ambient ha F G b m R := by
    refine ⟨Eventually.of_forall (fun i => ⟨(hi i).edge,by rw [hkm];exact (hi i).length,
      (hi i).free,(hi i).degree⟩),Eventually.of_forall (fun i => separate (hi i).bip),
      ht,upper_size (fun i => (Real.sq_sqrt (Nat.cast_nonneg _)).symm),
      ⟨max_eta he (fun _ => Nat.cast_nonneg _) (fun i => (hi i).block)⟩,
      max_eta he (fun _ => sq_nonneg _) (fun i => (hi i).colour),
      ⟨max_eta he (fun _ => Nat.cast_nonneg _) (fun i => (hi i).cost)⟩,
      upper_cap he (fun i => (hi i).cap)⟩
  exact impossible (u:=fun _ => 2) hv (Eventually.of_forall fun i => (hi i).bip)
    (Eventually.of_forall fun _ => le_rfl) (lower_delta hd (fun i => (hi i).heavy))

end Turaudit.Mass
