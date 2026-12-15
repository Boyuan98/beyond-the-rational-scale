import KWZ.Select

/-!
# Compressing a fixed long experiment
If nearly all T_a W T_b agree on almost every input with some row T_y,
the middle permutation W can be eliminated. No four-step model or
associativity assertion is an input to the theorem `rectangle_recovery`.
-/
namespace KWZ.Stability
open Equiv Finset
open scoped Classical
noncomputable section
universe w
variable {X : Type w} [Fintype X]

lemma hits_eq (p : X → Prop) : err (fun x => ¬p x) = #(univ.filter p) := by
  calc
    _ = ∑ _ ∈ univ.filter p, (1:ℕ) := by
      rw [err, sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases h : p x <;> simp [h,cost]
    _ = _ := by simp

lemma transfer {p q : X → Prop} (f : X → X)
    (hf : ∀ x y, p x → p y → f x = f y → x = y) (hh : ∀ x, p x → q (f x)) :
    err q ≤ err p := by
  have hi : Set.InjOn f (↑(univ.filter p)) := by
    intro a ha b hb hab
    exact hf a b (mem_filter.mp ha).2 (mem_filter.mp hb).2 hab
  have h : (univ.filter p).image f ⊆ univ.filter q := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,hh a (mem_filter.mp ha).2⟩
  have hc := card_le_card h
  rw [card_image_of_injOn hi,← hits_eq p,← hits_eq q] at hc
  have h₁ := err_compl p
  have h₂ := err_compl q
  omega

def rectangle (T : X → Perm X) (W : Perm X) (u : ℕ) (z : X × X) : Prop :=
  ∃ y, ham (T z.1 * W * T z.2) (T y) ≤ u

def shifted (T : X → Perm X) (e : X) (a : X) := T e * T a

variable {T : X → Perm X} {W : Perm X} {u t : ℕ}

omit [Fintype X] in
lemma invol_prod (hi : ∀ x y, T x (T x y) = y) (x : X) : T x * T x = 1 := by
  ext y
  exact hi x y

lemma shifted_symmetry (T : X → Perm X) (e : X) :
    symmetryErrors (shifted T e) = symmetryErrors T := by
  simp only [symmetryErrors,shifted,Perm.mul_apply,EmbeddingLike.apply_eq_iff_eq]

lemma reverse_pair (hi : ∀ x y, T x (T x y) = y) {a b e c d : X}
    (h₁ : ham (T e * W * T b) (T c) ≤ u)
    (h₂ : ham (T a * W * T b) (T d) ≤ u) :
    ham (shifted T e a * shifted T e c) (shifted T e c * shifted T e a) ≤ 4*u := by
  have h₀ : ∀ x, (T x)⁻¹ = T x := fun x => inv_eq_of_mul_eq_one_right (invol_prod hi x)
  have h₃ : ham (T a * T e * T c) (T d) ≤ u+u := by
    have h₄ : ham (T a * T e * T c) (T a * W * T b) ≤ u := by
      have h' : ham ((T a * T e) * T c) ((T a * T e) * (T e * W * T b)) ≤ u := by
        rw [ham_left]
        exact flip_dist h₁
      simpa only [← mul_assoc, mul_assoc (T a) (T e) (T e),invol_prod hi,mul_one] using h'
    exact via h₄ h₂
  have h₄ : ham (T c * T e * T a) (T d) ≤ u+u := by
    have h' : ham (T a * T e * T c)⁻¹ (T d)⁻¹ ≤ u+u := by rwa [ham_inv]
    simpa only [mul_inv_rev,h₀,← mul_assoc] using h'
  unfold shifted
  rw [mul_assoc (T e) (T a),mul_assoc (T e) (T c),ham_left,
      ← mul_assoc,← mul_assoc]
  exact (via h₃ (flip_dist h₄)).trans (by omega)

lemma compress (hi : ∀ x y, T x (T x y) = y) (hn : 4*u < Fintype.card X)
    (hs : symmetryErrors T ≤ u^2) (hr : err (rectangle T W u) ≤ u^2) :
    ∃ e, err (fun z : X × X =>
      ham (shifted T e z.1 * shifted T e z.2) (shifted T e z.2 * shifted T e z.1) ≤ 4*u) ≤
      u^2 + 2*u*Fintype.card X := by
  let p := rectangle T W u
  have hh := markov_square (p := p) hr
  obtain ⟨e,he⟩ := err_some (hh.trans_lt (by omega))
  let U := fun b => symRow T u b ∧ p (e,b)
  have hu : err U ≤ 2*u := by
    have h := markov_square (p := fun z : X × X => T z.1 z.2 = T z.2 z.1) hs
    have h' : err (symRow T u) ≤ u := h
    exact (err_and _ _).trans ((Nat.add_le_add h' he).trans (by omega))
  have hl : ∀ b, ∃ c, U b → ham (T e * W * T b) (T c) ≤ u := by
    intro b
    by_cases h : U b
    · obtain ⟨c,hc⟩ := h.2
      exact ⟨c,fun _ => hc⟩
    · exact ⟨e,fun hb => (h hb).elim⟩
  choose f hf using hl
  have hinj : ∀ b c, U b → U c → f b = f c → b = c := by
    intro b c hb hc hbc
    have h := hf b hb
    rw [hbc] at h
    have he' := via h (flip_dist (hf c hc))
    rw [ham_left] at he'
    exact separate hb.1 hc.1 he' (by omega)
  let q := fun z : X × X => p z ∧ U z.2
  have hq := err_and p (fun z : X × X => U z.2)
  rw [err_snd] at hq
  have hb : err q ≤ u^2 + 2*u*Fintype.card X := by
    apply hq.trans
    rw [mul_comm (2*u)]
    exact Nat.add_le_add hr (Nat.mul_le_mul_left _ hu)
  refine ⟨e,le_trans (transfer (p := q) (fun z => (z.1, f z.2)) ?_ ?_) hb⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ h₁ h₂ h
    change (a,f b) = (c,f d) at h
    obtain ⟨hac,hbd⟩ := Prod.mk.inj h
    exact Prod.ext hac (hinj b d h₁.2 h₂.2 hbd)
  · rintro ⟨a,b⟩ ⟨⟨d,hd⟩,hb⟩
    exact reverse_pair hi (hf b hb) hd

lemma comm_bound (A : X → Perm X) (d : ℕ) :
    commErrors A ≤ Fintype.card X ^ 2 * d + Fintype.card X *
      err (fun z : X × X => ham (A z.1 * A z.2) (A z.2 * A z.1) ≤ d) := by
  let f := fun z : X × X => ham (A z.1 * A z.2) (A z.2 * A z.1)
  have h (z : X × X) : f z ≤ d + Fintype.card X * cost (f z ≤ d) := by
    have hu : f z ≤ Fintype.card X := err_le_card _
    unfold cost
    split <;> simp <;> omega
  have hm := sum_le_sum (s := univ) (fun z _ => h z)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_prod,
      smul_eq_mul,← sq] at hm
  exact hm

/-- The parameters u and t are integer error thresholds. The condition
9*u*n² ≤ t³ is a convenient sufficient condition for the two averaging steps. -/
theorem rows_from_rectangle (hi : ∀ x y, T x (T x y) = y)
    (hn : 192*t < Fintype.card X) (hut : u ≤ t) (hscale : 9*u*(Fintype.card X)^2 ≤ t^3)
    (hs : symmetryErrors T ≤ u^2) (hr : err (rectangle T W u) ≤ u^2) :
    ∃ e U, Rows (shifted T e) (3*t) U := by
  obtain ⟨e,he⟩ := compress hi (by omega) hs hr
  have hsym : symmetryErrors (shifted T e) ≤ u^2 := (shifted_symmetry T e).le.trans hs
  have hcomm := (comm_bound (shifted T e) (4*u)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left (Fintype.card X) he) _)
  refine ⟨e,select_rows hn (hsym.trans (Nat.pow_le_pow_left hut _)) ?_⟩
  apply (assoc_le_comm (shifted T e)).trans
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ hsym) hcomm).trans
  have hu : u ≤ Fintype.card X := by omega
  have hmu := Nat.mul_le_mul_left (u * Fintype.card X) hu
  nlinarith only [hmu,hscale]

theorem rectangle_recovery (hi : ∀ x y, T x (T x y) = y)
    (hn : 192*t < Fintype.card X) (hut : u ≤ t) (hscale : 9*u*(Fintype.card X)^2 ≤ t^3)
    (hs : symmetryErrors T ≤ u^2) (hr : err (rectangle T W u) ≤ u^2) :
    ∃ (K : Type w) (_ : AddCommGroup K) (_ : Finite K)
      (U : X → Prop) (φ : X → K) (h : K),
      err U ≤ 3*t ∧ Set.InjOn φ {x | U x} ∧
      Fintype.card X ≤ Nat.card K + 3*t ∧
      Nat.card K * Fintype.card X ≤ Fintype.card X * Fintype.card X + Nat.card K * (6*t) ∧
      err (tripleLaw φ U T h) ≤ 2*(u^2 + 36*t*Fintype.card X) := by
  obtain ⟨e,U,r⟩ := rows_from_rectangle hi hn hut hscale hs hr
  obtain ⟨h,hh⟩ := affine_recovery (τ := T e) hi r
  refine ⟨r.K,inferInstance,inferInstance,U,r.embed,h,r.many,r.injective_on,r.lower,?_,?_⟩
  · rw [show 6*t = 2*(3*t) by omega]
    exact r.upper
  · exact hh.trans (by nlinarith only [hs])

end
end KWZ.Stability
