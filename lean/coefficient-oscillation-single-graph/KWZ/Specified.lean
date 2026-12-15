import KWZ.Carrier

/-! # Uniform estimates in both directions of a retained edge -/
namespace KWZ.Short
open SimpleGraph Finset Uniform Transition Extract Codegree
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] [Nonempty X] {G : SimpleGraph X} {D : ℝ}

lemma possible_rate (hc : Cap G D) (hD : 1 ≤ D) (x u : X) :
    rate (possible G x u) ≤ 7 * (D / size X) := by
  have hr := rate_union (p := fun k (y : X) => (decode G u x k).1 = y)
    (fun k => (rate_point _).le)
  have hs : size Key = 6 := by simp [Key,size]
  rw [hs] at hr
  have hx : rate (G.Adj x) ≤ D / size X := rate_upper (hc x)
  apply (rate_or _ _).trans
  linarith only [hr,hx,div_le_div_of_nonneg_right hD (size_nn X)]

lemma options_rate (hc : Cap G D) (hD : 1 ≤ D) (u : X × X) (x : X) :
    rate (options G u x) ≤ 15 * (D / size X) := by
  apply (rate_or (fun b => x = b) (fun b => possible G x u.1 b ∨ possible G x u.2 b)).trans
  rw [rate_point]
  linarith only [rate_or (possible G x u.1) (possible G x u.2),possible_rate hc hD x u.1,
    possible_rate hc hD x u.2,div_le_div_of_nonneg_right hD (size_nn X)]

def prescribed (G : SimpleGraph X) (i : Ix) (u : X × X) (P : X → Prop) (a : Joint X) :=
  P (a.1 0) ∧ Success G (fromLeft G a) ∧ Success G (fromRight G a) ∧ corner G a i = u

omit [Nonempty X] in
lemma fixed_corner (G : SimpleGraph X) (i : Ix) (u : X × X) (w : Word X) :
    rate (fun s : Seed X × Seed X => Success G (fromLeft G (w,s)) ∧
      Success G (fromRight G (w,s)) ∧ corner G (w,s) i = u) ≤ (1/size X)^2 := by
  let p := fun (x : X) (s : Seed X) => Success G (run G (w,s)) ∧ x = (run G (w,s)).1 i
  have h (x : X) : rate (p x) ≤ 1 / size X :=
    (fixed_position G i w (fun y => x = y)).trans_eq (rate_point x)
  rw [sq]
  apply le_trans _ (mul_le_mul (h u.1) (h u.2) (rate_nn _)
    (div_nonneg zero_le_one (size_nn X)))
  rw [← rate_split]
  apply rate_le
  rintro s ⟨hx,hy,he⟩
  exact ⟨⟨hx,congrArg Prod.fst he.symm⟩,⟨hy,congrArg Prod.snd he.symm⟩⟩

lemma prescribed_rate (G : SimpleGraph X) (i : Ix) (u : X × X) (P : X → Prop) :
    rate (prescribed G i u P) ≤ (1/size X)^2 * rate P := by
  rw [rate_prod,← coord₁ (0 : Step) P]
  change _ ≤ _ * avg (fun w : Word X => pay (P (w 0)) 1)
  rw [← avg_scale]
  apply avg_order
  intro w
  unfold prescribed
  dsimp only
  rw [rate_guard,← mul_pay,mul_one]
  by_cases hp : P (w 0)
  · rw [pay_yes hp,pay_yes hp]
    exact fixed_corner G i u w
  · simp [hp]

lemma label_rate (hc : Cap G D) (hD : 1 ≤ D) (i : Ix) (u : X × X) (x : X) :
    rate (prescribed G i u (options G u x)) ≤ 15*D / (size X)^3 := by
  apply (prescribed_rate G i u (options G u x)).trans
  apply (mul_le_mul_of_nonneg_left (options_rate hc hD u x) (sq_nonneg _)).trans_eq
  ring

end
end KWZ.Short
