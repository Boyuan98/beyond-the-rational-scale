module

public import Audit.Trials

/-! §6.3: one fixed linear combination of the rich set has more than
half of the field as image, hence its difference set is everything. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Trials
open Finset
open scoped Classical

variable {X R I : Type*} [Field R] [Fintype R] [Fintype I]

def collisions (S : Finset X) (f : X → R) :=
  ∑ x ∈ S, ∑ y ∈ S, if f x = f y then 1 else 0

omit [Fintype R] [Field R] in
theorem image_bound (S : Finset X) (f : X → R) :
    S.card^2 ≤ (S.image f).card * collisions S f := by
  let a := fun r x => if f x = r then 1 else (0:ℕ)
  let b := fun r => ∑ x ∈ S, a r x
  have hb : ∑ r ∈ S.image f, b r = S.card := by
    unfold b
    rw [sum_comm]
    have he : ∀ x ∈ S, (∑ r ∈ S.image f, a r x) = 1 := by
      intro x hx
      simp [a,mem_image_of_mem f hx]
    rw [sum_congr rfl he]
    simp
  have hc : ∑ r ∈ S.image f, b r^2 = collisions S f := by
    unfold b collisions
    simp_rw [sq,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [sum_eq_single_of_mem (f x) (mem_image_of_mem f hx)]
    · simp [a,eq_comm]
    · intro r _ hr
      simp [a,hr.symm]
  have hh := sum_mul_sq_le_sq_mul_sq (S.image f) (fun _ => 1) b
  simpa only [one_mul,hb,hc,one_pow,sum_const,smul_eq_mul,mul_one] using hh

def form (w x : I → R) := ∑ i, w i * x i

omit [Fintype R] in
theorem linear_add (a b x : I → R) : form (a+b) x = form a x + form b x := by
  simp [form,add_mul,sum_add_distrib]

theorem one_pair {x y : I → R} (hne : x ≠ y) :
    (∑ w, if form w x = form w y then 1 else (0:ℕ))*Fintype.card R ≤
      Fintype.card (I → R) := by
  obtain ⟨j,hj⟩ : ∃ i, x i ≠ y i := by
    by_contra! hh
    exact hne (funext hh)
  let d := fun c : R => fun i => if i=j then c/(x j-y j) else 0
  have hd : ∀ c, form (d c) x - form (d c) y = c := by
    intro c
    simp only [form,d,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,← mul_sub]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hj)
  let S := univ.filter fun w => form w x = form w y
  have hi : Function.Injective (fun z : S × R => z.1.val + d z.2) := by
    rintro ⟨a,c⟩ ⟨b,e⟩ he
    change a.val+d c=b.val+d e at he
    have ha := (mem_filter.mp a.property).2
    have hb := (mem_filter.mp b.property).2
    have hce : c=e := by
      have hh := congrArg (fun z => form z x-form z y) he
      simp only [linear_add,ha,hb,add_sub_add_left_eq_sub,hd] at hh
      exact hh
    rw [hce] at he
    exact Prod.ext (Subtype.ext (add_right_cancel he)) hce
  have he := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod,Fintype.card_coe] at he
  simpa only [sum_boole,Nat.cast_id] using he

theorem average (S : Finset (I → R)) :
    (∑ w, collisions S (form w))*Fintype.card R ≤
      Fintype.card (I → R)*(S.card^2 + S.card*Fintype.card R) := by
  unfold collisions
  rw [sum_comm,sum_mul]
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ S,
        (Fintype.card (I → R) + (if x=y then Fintype.card (I → R)*Fintype.card R else 0)) := by
      apply sum_le_sum
      intro x _
      rw [sum_comm,sum_mul]
      apply sum_le_sum
      intro y _
      by_cases e : x=y
      · subst y; simp
      rw [ite_eq_right e,add_zero]
      exact one_pair e
    _ = _ := by
      simp [sum_add_distrib]
      ring

theorem large_image (S : Finset (I → R)) (h : Fintype.card R < S.card) :
    ∃ w, Fintype.card R < 2*(S.image (form w)).card := by
  by_contra! hn
  have lower : ∀ w, 2*S.card^2 ≤ collisions S (form w)*Fintype.card R := by
    intro w
    exact (Nat.mul_le_mul_left 2 (image_bound S (form w))).trans
      (by rw [← mul_assoc,mul_comm (collisions _ _)];exact Nat.mul_le_mul_right _ (hn w))
  have ht := sum_le_sum (s:=univ) (fun w _ => lower w)
  rw [sum_const,smul_eq_mul,card_univ,←sum_mul] at ht
  have hh := Nat.le_of_mul_le_mul_left (ht.trans (average S)) Fintype.card_pos
  nlinarith [Nat.mul_lt_mul_of_pos_left h (Fintype.card_pos.trans h)]

theorem all_differences (S : Finset (I → R)) (h : Fintype.card R < S.card) :
    ∃ w : I → R, ∀ y : R, ∃ a ∈ S, ∃ b ∈ S, y = ∑ i, w i * (a i-b i) := by
  obtain ⟨w,hw⟩ := large_image S h
  let A := S.image (form w)
  refine ⟨w,?_⟩
  intro y
  let B := A.image (fun z => y+z)
  have hc : B.card = A.card := card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  have hcap : (A ∩ B).Nonempty := by
    apply card_pos.mp
    have hsum := card_union_add_card_inter A B
    have hu := card_le_univ (A ∪ B)
    change Fintype.card R < 2*A.card at hw
    omega
  obtain ⟨z,hz⟩ := hcap
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h₁
  obtain ⟨z',hz',he⟩ := mem_image.mp h₂
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz'
  refine ⟨a,ha,b,hb,?_⟩
  simp only [mul_sub,sum_sub_distrib]
  change y = form w a - form w b
  rw [← he,add_sub_cancel_right]

theorem powers (S : Finset R) {b : ℕ} (h : Fintype.card R < S.card^b) :
    ∃ w : Fin b → R, ∀ y : R, ∃ a c : Fin b → S,
      y = ∑ i, w i * ((a i).val-(c i).val) := by
  let f : (Fin b → S) → Fin b → R := fun x i => (x i).val
  have hi : Function.Injective f := fun _ _ he => funext fun i => Subtype.ext (congrFun he i)
  have hcard : Fintype.card R < (univ.image f).card := by
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact h
  obtain ⟨w,hw⟩ := all_differences _ hcard
  refine ⟨w,?_⟩
  intro y
  obtain ⟨a,ha,c,hc,he⟩ := hw y
  obtain ⟨a,-,rfl⟩ := mem_image.mp ha
  obtain ⟨c,-,rfl⟩ := mem_image.mp hc
  exact ⟨a,c,he⟩

end Turaudit.Trials
