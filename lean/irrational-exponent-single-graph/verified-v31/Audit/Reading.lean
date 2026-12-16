module

public import Audit.Arithmetic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.CharP.Basic

/-! The bounded tests have already been transferred to the recovered field.
The inductions in this file are INTERNAL to that field: they require
no simultaneous realization of the whole orbit by a model. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Reading

variable {G K : Type*} [CommGroup G] [Field K] {g : G} {f : G → K}

def Rules (g : G) (f : G → K) :=
  f 1 = 0 ∧ ∀ x : G, x ≠ g⁻¹ → f (g*x) = f x + 1

theorem walk (r : Rules g f) (x : G) (n : ℕ)
    (h : ∀ i : ℕ, i < n → g^i*x ≠ g⁻¹) :
    f (g^n*x) = f x + (n:K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,r.2 _ (h n (by omega)),ih (fun i hi => h i (by omega))]
    push_cast
    ring

theorem read_power (r : Rules g f) {i : ℕ} (hi : i < orderOf g) :
    f (g^i) = (i:K) := by
  have hh : ∀ j : ℕ, j < i → g^j*1 ≠ g⁻¹ := by
    intro j hj he
    rw [mul_one] at he
    have h1 : g^(j+1) = 1 := by rw [pow_succ,he,inv_mul_cancel]
    exact (not_le.mpr (show j+1 < orderOf g by omega))
      (orderOf_le_of_pow_eq_one (by omega) h1)
  simpa [r.1] using walk r 1 i hh

theorem wrap (r : Rules g f) (hchar : (orderOf g : K) ≠ 0)
    {i j : ℕ} (hi : i < orderOf g) (hj : j < orderOf g) :
    f (g^i) + f (g^j/g^i) = f (g^j) ↔ i ≤ j := by
  rw [read_power r hi,read_power r hj]
  by_cases h : i ≤ j
  · have he : g^j/g^i = g^(j-i) := by
      rw [div_eq_iff_eq_mul,← pow_add,Nat.sub_add_cancel h]
    rw [he,read_power r (by omega : j-i < orderOf g),Nat.cast_sub h]
    exact iff_of_true (by ring) h
  · have hn : i ≤ j+orderOf g := by omega
    have he : g^j/g^i = g^(j+orderOf g-i) := by
      rw [div_eq_iff_eq_mul,← pow_add,Nat.sub_add_cancel hn,pow_add,pow_orderOf_eq_one,mul_one]
    rw [he,read_power r (by omega : j+orderOf g-i < orderOf g),Nat.cast_sub hn,Nat.cast_add]
    apply iff_of_false _ h
    intro hc
    apply hchar
    exact add_left_cancel (a := (j:K)) (by rw [add_zero]; convert hc using 1; ring)

variable [Fintype G]

theorem order_nonzero (g : G) (hchar : (Fintype.card G : K) ≠ 0) :
    (orderOf g : K) ≠ 0 := by
  obtain ⟨m,hm⟩ := orderOf_dvd_card (x:=g)
  intro h; apply hchar
  rw [hm,Nat.cast_mul,h,zero_mul]

theorem orbit (r : Rules g f) (hchar : (Fintype.card G : K) ≠ 0) (x : G) :
    ∃ i : ℕ, i < orderOf g ∧ g^i = x := by
  by_contra! h
  have hh : ∀ j : ℕ, j < orderOf g → g^j*x ≠ g⁻¹ := by
    intro j hj he
    apply h (orderOf g - (j+1)) (by omega)
    apply mul_left_cancel (a := g^(j+1))
    rw [← pow_add,Nat.add_sub_of_le hj,pow_orderOf_eq_one,pow_succ',mul_assoc,he,
      mul_inv_cancel]
  have hc := walk r x (orderOf g) hh
  rw [pow_orderOf_eq_one,one_mul] at hc
  apply order_nonzero g hchar
  apply add_left_cancel (a := f x)
  rw [add_zero]
  exact hc.symm

theorem generator (r : Rules g f) (hchar : (Fintype.card G : K) ≠ 0) :
    orderOf g = Fintype.card G := by
  have hs : Function.Surjective (fun i : Fin (orderOf g) => g^(i:ℕ)) := by
    intro x
    obtain ⟨i,hi,he⟩ := orbit r hchar x
    exact ⟨⟨i,hi⟩,he⟩
  have h := Fintype.card_le_of_surjective _ hs
  rw [Fintype.card_fin] at h
  exact le_antisymm (Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card) h

omit [Fintype G] in
theorem last (r : Rules g f) (h : 0 < orderOf g) :
    f g⁻¹ + 1 = (orderOf g : K) := by
  have he : g⁻¹ = g^(orderOf g - 1) := by
    apply mul_right_cancel (b := g)
    rw [inv_mul_cancel,← pow_succ,Nat.sub_add_cancel h,pow_orderOf_eq_one]
  rw [he,read_power r (by omega : orderOf g - 1 < orderOf g), Nat.cast_sub h,Nat.cast_one]
  ring

theorem char_size {p B : ℕ} [CharP K p] (hp : 0 < p)
    (r : Rules g f) (hchar : (Fintype.card G : K) ≠ 0)
    (h : Function.Injective (fun a : G × G × Fin B =>
      f a.1 + (f g⁻¹+1)*f a.2.1 + (a.2.2.val:K)*(f g⁻¹+1)^2)) :
    B*(Fintype.card G)^2 ≤ p := by
  choose i _hi he using orbit r hchar
  have hf : ∀ x : G, f x = (i x:K) := fun x => by
    simpa only [he x] using (read_power r (_hi x))
  let val : G × G × Fin B → ℕ := fun a =>
    i a.1 + orderOf g*i a.2.1 + a.2.2.val*(orderOf g)^2
  let digit := fun a => (⟨val a % p,Nat.mod_lt _ hp⟩ : Fin p)
  have hd : Function.Injective digit := by
    intro a b hab
    apply h
    have heq := congrArg Fin.val hab
    change val a % p = val b % p at heq
    have hcast : (val a:K) = (val b:K) := by
      rw [CharP.cast_eq_mod K p (val a),CharP.cast_eq_mod K p (val b),heq]
    simp only [val,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at hcast
    simp only [last r (orderOf_pos _)]
    simp only [hf]
    exact hcast
  have hc := Fintype.card_le_of_injective digit hd
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hc
  exact (le_of_eq (by ring)).trans hc

end Turaudit.Reading
