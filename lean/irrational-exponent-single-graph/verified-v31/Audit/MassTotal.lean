module

public import Audit.MassSides

/-! The heavy-path contradiction only requires a threshold of two. The legal threshold used by the subsequent fixed-parameter proof is larger. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Mass
open Finset SimpleGraph Rect Cubic CycleGroup Filter PowScale
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {k u : ℕ → ℕ}

theorem impossible (hv : Ambient hn F J b m R)
    (hb : ∀ᶠ i in atTop, (J i).IsBipartite)
    (ha : ∀ᶠ i in atTop, 2≤u i)
    (hh : LowerRate b (fun i => heavy (J i) (u i)) 4) : False := by
  have he : ∀ᶠ i in atTop, ∃ H : Reln (X i), Inside (J i) H ∧ heavy (J i) (u i) ≤ 2*excess H 1 := by
    filter_upwards [hb,ha] with i hi ht
    exact one_side hi ht
  obtain ⟨H,h⟩ := selectEventually he
  exact Subcritical.sparse (H:=H) (a:=fun _ => 1) hv (h.mono fun _ hi => hi.1)
    (Eventually.of_forall fun _ => one_pos) (hh.charge (j:=2) (h.mono fun _ hi => hi.2))

theorem times_large {d : ℕ} (hd : 0<d) : 2≤1000*d := by omega

theorem threshold_ge {P L U V : Type*} [Fintype P] [Fintype L] [Fintype U] [Fintype V]
    {I : P → L → Prop} (B : Glue.Block U V) (e : Glue.Edge I) :
    2 ≤ Core.threshold B I := by
  have hp : 0<Fintype.card (P ⊕ L) := Fintype.card_pos_iff.mpr ⟨.inl e.val.1⟩
  have hh := Glue.reserve_room (Glue.triple B) I
  have hx := Nat.lt_of_lt_of_le hp ((Nat.le_add_right _ _).trans hh)
  exact times_large hx

theorem antitone {W : Type*} [Fintype W] (G : SimpleGraph W) {s t : ℕ} (h : s≤t) :
    heavy G t ≤ heavy G s := by
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  split
  · next he =>
    rw [ite_eq_left (show x≠y ∧ s ≤ cod G x y from ⟨he.1,h.trans he.2⟩)]
  · exact Nat.zero_le _

end Turaudit.Mass
