import KWZ.FamilyGraph
import KWZ.Lower

/-! # The field bound for every even row length -/
namespace KWZ.Family
open SimpleGraph Finset FieldModel
variable {m : ℕ}

/-- In each step the difference of the two rows changes sign.
The two final points must therefore coincide. -/
theorem closing_eq (hm : Odd m) {A : Type*} [AddCommGroup A] (u : Point m → A)
    (law : ∀ r b, u (left r b) + u (right r b) + u (label r b) = 0) :
    u (close false) = u (close true) := by
  let d := fun i => u (row false i) - u (row true i)
  have step (i : Fin m) : d i.succ = -d i.castSucc := by
    have h := law false (.inl i)
    have g := law true (.inl i)
    simp only [left, right, label] at h g
    calc
      _ = (u (row false i.castSucc) + u (row false i.succ) + u (shared i)) -
          (u (row true i.castSucc) + u (row true i.succ) + u (shared i)) -
          d i.castSucc := by unfold d; abel
      _ = _ := by rw [h, g, sub_zero, zero_sub]
  have ev : ∀ k : ℕ, ∀ hk : 2*k < m+1, d ⟨2*k,hk⟩ = d 0 := by
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro hk
      let a : Fin m := ⟨2*k,by omega⟩
      let b : Fin m := ⟨2*k+1,by omega⟩
      have he : (⟨2*(k+1),hk⟩ : Fin (m+1)) = b.succ := Fin.ext (by simp [b]; omega)
      rw [he, step, show b.castSucc = a.succ by rfl, step, neg_neg]
      exact ih (by omega)
  obtain ⟨k,hk⟩ := hm
  have hl : d (Fin.last m) = -d 0 := by
    let i : Fin m := ⟨2*k,by omega⟩
    have he : Fin.last m = i.succ := Fin.ext (by simp [i,hk])
    rw [he,step]
    exact congrArg Neg.neg (ev k (by omega))
  have h := law false (.inr ())
  have g := law true (.inr ())
  simp only [left, right, label] at h g
  apply sub_eq_zero.mp
  calc
    _ = (u (row false (Fin.last m)) + u (row false 0) + u (close false)) -
        (u (row true (Fin.last m)) + u (row true 0) + u (close true)) -
        (d (Fin.last m) + d 0) := by unfold d; abel
    _ = 0 := by rw [h, g, hl, neg_add_cancel, sub_zero, sub_zero]

theorem free_of_triple_law (hm : Odd m) {A : Type*} [AddCommGroup A] (G : SimpleGraph A)
    (law : ∀ {w z x y t : A}, w ≠ z → x ≠ y → x ≠ t → y ≠ t →
      G.Adj w x → G.Adj w y → G.Adj w t → G.Adj z x → G.Adj z y → G.Adj z t →
      x + y + t = 0) : (H m).Free G := by
  rintro ⟨φ⟩
  haveI : NeZero m := ⟨by obtain ⟨k,hk⟩ := hm;omega⟩
  let u : Point m → A := fun p => φ (.inl p)
  have hi : Function.Injective u := fun a b h =>
    Sum.inl.inj (φ.injective (show φ (.inl a) = φ (.inl b) from h))
  have hs : ∀ r b, u (left r b) + u (right r b) + u (label r b) = 0 := by
    intro r b
    obtain ⟨h1,h2,h3⟩ := block_ne r b
    let p : Vertex m := .inr (r,b,false)
    let q : Vertex m := .inr (r,b,true)
    have hpq : φ p ≠ φ q := fun h => (show p ≠ q by simp [p,q]) (φ.injective h)
    refine law hpq (hi.ne h1) (hi.ne h2) (hi.ne h3) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      apply φ.toHom.map_adj
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  exact (show close (m := m) false ≠ close true by simp [close]) (hi (closing_eq hm u hs))

theorem field_free (hm : Odd m) (E : Type) [Field E] [Algebra (ZMod 3) E] [CharP E 3] :
    (H m).Free (graph (proj E)) := by
  apply free_of_triple_law hm
  intro w z x y t hwz hxy hxt hyt a b c d e f
  exact triple (proj E) (small E) (char_three E) hwz hxy hxt hyt a.1 b.1 c.1 d.1 e.1 f.1

theorem odd_lower (hm : Odd m) (k : ℕ) : 3^(k+1) * (peak k - 1) ≤ 2 * ex m (peak k) := by
  classical
  let E := GaloisField 3 (k+1)
  letI : Fintype E := Fintype.ofFinite _
  letI : Fintype (Coset E) := Fintype.ofFinite _
  have he : Fintype.card E = 3^(k+1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 (k+1) (Nat.succ_ne_zero _)
  have hc : Fintype.card (Coset E) = 3^k := by
    have h := card_coset E
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, he, pow_succ] at h
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) h.symm
  have hv : Fintype.card (E × Coset E) = peak k := by
    rw [Fintype.card_prod, he, hc, ← pow_add, peak_power]
    congr 1
    omega
  have hem := card_edgeFinset_le_extremalNumber (field_free hm E)
  have hg := edges (proj E) (char_three E)
  rw [hv] at hem
  rw [hv, he] at hg
  have hq : 3^(k+1) * (peak k - 1) = 2 * #(graph (proj E)).edgeFinset := by
    apply Nat.add_right_cancel (m := 3^(k+1))
    rw [hg, ← mul_add_one, Nat.sub_add_cancel (show 1 ≤ peak k from peak_pos k), mul_comm]
  rw [hq]
  exact Nat.mul_le_mul_left _ hem

theorem peak_bound (hm : Odd m) : PeakBound (ex m) := by
  intro k
  have hq : (3^(k+1) : ℕ)^2 = 3 * peak k := by
    rw [← pow_mul, peak_power, ← pow_succ', show (k+1)*2 = 2*k+1+1 by omega]
  have h := Nat.pow_le_pow_left (odd_lower hm k) 2
  rwa [mul_pow, hq, mul_pow, show (2:ℕ)^2 = 4 by decide] at h

theorem unconditional_lower (hm : Odd m) (n : ℕ) (h : 3 ≤ n) : n^3 ≤ 4 * 9^3 * ex m n^2 := by
  -- Independent of all upper-bound and stability assertions.
  exact lower_all_of_peak (ex_mono m) (peak_bound hm) n h

end KWZ.Family
