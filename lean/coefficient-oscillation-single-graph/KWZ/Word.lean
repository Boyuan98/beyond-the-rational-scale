import KWZ.Combined

/-! # Expanding products over words and extracting cycles -/
namespace KWZ.Walk
open Matrix Finset
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {m i j : ℕ}

def word {R : Type*} [Monoid R] (f : Fin m → R) : R := (List.ofFn f).prod

lemma word_cons {R : Type*} [Monoid R] (f : Fin (m+1) → R) :
    word f = f 0 * word (fun t : Fin m => f t.succ) := by
  rw [word, List.ofFn_succ,List.prod_cons]
  rfl

lemma word_const {R : Type*} [Monoid R] (M : R) : word (fun _ : Fin m => M) = M^m := by
  simp [word,List.ofFn_const,List.prod_replicate]

lemma word_one {R : Type*} [Monoid R] (A B : R) (hi : i < m) :
    word (fun t : Fin m => if t.val = i then B else A) = A^i * B * A^(m-i-1) := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rw [word_cons]
    cases i with
    | zero =>
      simp only [Fin.val_zero, if_true, Fin.val_succ,Nat.succ_ne_zero,if_false, word_const,
        pow_zero,one_mul,Nat.sub_zero,Nat.add_sub_cancel]
    | succ i =>
      simp only [Fin.val_zero,Nat.zero_ne_add_one,if_false,Fin.val_succ,Nat.succ.injEq,
        Nat.succ_sub_succ_eq_sub]
      rw [ih (by omega), pow_succ']
      simp only [_root_.mul_assoc]

lemma word_two {R : Type*} [Monoid R] (A B : R) (hij : i < j) (hj : j < m) :
    word (fun t : Fin m => if t.val = i ∨ t.val = j then B else A) =
      A^i * B * A^(j-i-1) * B * A^(m-j-1) := by
  induction m generalizing i j with
  | zero => omega
  | succ m ih =>
    rw [word_cons]
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp only [Fin.val_zero, true_or, if_true, Fin.val_succ,Nat.succ_ne_zero,false_or,
          Nat.succ.injEq,pow_zero,one_mul,Nat.sub_zero,
          Nat.succ_sub_succ_eq_sub]
        rw [word_one A B (by omega : j < m)]
        simp only [_root_.mul_assoc]
      | succ i =>
        simp only [Fin.val_zero,Nat.zero_ne_add_one,false_or,if_false,Fin.val_succ,Nat.succ.injEq,
          Nat.succ_sub_succ_eq_sub]
        rw [ih (by omega) (by omega),pow_succ']
        simp only [_root_.mul_assoc]

lemma word_sum (A : Fin m → E → Matrix V V ℝ) :
    ∑ f : Fin m → E, word (fun i => A i (f i)) = word (fun i => ∑ e, A i e) := by
  induction m with
  | zero => simp [word]
  | succ m ih =>
    let e := Fin.consEquiv (n := m) (fun _ => E)
    rw [← e.sum_comp, Fintype.sum_prod_type, word_cons (fun i => ∑ e, A i e)]
    simp only [word_cons (m := m), e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    simp_rw [← Matrix.mul_sum,ih (fun i => A i.succ)]
    rw [← Matrix.sum_mul]

lemma word_nn (A : Fin m → Matrix V V ℝ) (hn : ∀ i x y, 0 ≤ A i x y) (x y : V) :
    0 ≤ word A x y := by
  induction m generalizing x y with
  | zero => simp [word,one_apply]; split <;> simp
  | succ m ih =>
    rw [word_cons]
    exact nonneg_mul (hn 0) (fun i j => by
      exact ih (fun k => A k.succ) (fun k => hn _) i j) x y

def Link (src dst : E → V) (f : Fin m → E) (x y : V) : Prop :=
  (m = 0 → x = y) ∧ (∀ i : Fin m, i.val = 0 → src (f i) = x) ∧
    (∀ i : Fin m, i.val + 1 = m → dst (f i) = y) ∧
    ∀ i j : Fin m, i.val + 1 = j.val → dst (f i) = src (f j)

omit [Fintype E] in
lemma link_of_ne {A : E → Matrix V V ℝ} {src dst : E → V}
    (hs : ∀ e x y, A e x y ≠ 0 → src e = x ∧ dst e = y)
    {f : Fin m → E} {x y : V} (h : word (fun i => A (f i)) x y ≠ 0) :
    Link src dst f x y ∧ ∀ i, A (f i) (src (f i)) (dst (f i)) ≠ 0 := by
  induction m generalizing x with
  | zero =>
    have he : x = y := by
      by_contra h'
      simp [word,h'] at h
    refine ⟨⟨fun _ => he,?_,?_,?_⟩,?_⟩ <;> intro i <;> exact Fin.elim0 i
  | succ m ih =>
    rw [word_cons,mul_apply] at h
    obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hz
    obtain ⟨he,hf⟩ := hs (f 0) x z h₁
    obtain ⟨⟨h₀,hi,hj,hij⟩,hv⟩ := ih (f := fun i => f i.succ) h₂
    refine ⟨⟨by omega,?_,?_,?_⟩,?_⟩
    · intro i hi'
      rwa [show i = 0 from Fin.ext hi']
    · intro i
      cases i using Fin.cases with
      | zero => intro h'; simp only [Fin.val_zero] at h'; exact hf.trans (h₀ (by omega))
      | succ i => intro h'; simp only [Fin.val_succ] at h'; exact hj i (by omega)
    · intro i j h'
      cases j using Fin.cases with
      | zero => simp at h'
      | succ j =>
        cases i using Fin.cases with
        | zero => simp only [Fin.val_zero,Fin.val_succ] at h'; exact hf.trans (hi j (by omega)).symm
        | succ i => simp only [Fin.val_succ] at h'; exact hij i j (by omega)
    · intro i
      cases i using Fin.cases with
      | zero => rwa [he,hf]
      | succ i => exact hv i

end KWZ.Walk
