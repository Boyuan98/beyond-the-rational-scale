module

public import Audit.Lattice
public import Audit.Ortho
public import Audit.CodeSize

/-! Forward direction of the separation code, §3.2.
The trace target H need not be the prime field. This is essential
for the optional ordinary-PNT construction. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Box
open Module Finset
open scoped Classical

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}

theorem frame_square {T : L →ₗ[K] K} {e : Fin n → L} (h : UnitFrame T e)
    (f : Fin n → K) :
    T ((∑ i, f i • e i)^2) = ∑ i, f i ^ 2 := by
  rw [sq,sum_mul,map_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_mul_assoc,map_smul,mul_sum,map_sum,sum_eq_single i]
  · rw [mul_smul_comm,map_smul,h.2 i,smul_eq_mul,smul_eq_mul,mul_one,sq]
  · intro j _ hji
    rw [mul_smul_comm,map_smul,h.1 i j hji.symm,smul_zero]
  · simp

variable {p : ℕ} [Fact p.Prime] [Fintype L] [Algebra (ZMod p) L]

theorem prime_box (T : L →ₗ[ZMod p] ZMod p) (hs : ∃ y, T y = 1)
    (ha : 6 ≤ finrank (ZMod p) L) (hp : finrank (ZMod p) L ^ 10 < p) :
    ∃ W : Finset L, Fintype.card L ≤ W.card^3 ∧
      ∀ x ∈ W, ∀ y ∈ W, x ≠ y → T ((y-x)^2) ≠ 0 := by
  let A := finrank (ZMod p) L
  let B := Nat.sqrt (p/A)
  have hp2 : 2 < p := lt_of_lt_of_le (by omega : 2 < A)
    ((Nat.le_self_pow (by decide : 10 ≠ 0) A).trans hp.le)
  have ht : (2:ZMod p) ≠ 0 := by
    have hn : ((2:ℕ):ZMod p) ≠ 0 := fun h => hp2.not_ge
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ p).mp h))
    simpa only [Nat.cast_ofNat] using hn
  have ho : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    exact (Nat.Prime.eq_two_or_odd (Fact.out : p.Prime)).resolve_left hp2.ne'
  obtain ⟨e,he⟩ := frame ht ho hs (show A-1 < A by omega)
  obtain ⟨hb,hh,hsize⟩ := side_length ha hp
  let f := fun x : Fin (A-1) → Fin B => ∑ i, ((x i).val:ZMod p) • e i
  have hsep : ∀ {x y}, x ≠ y → T ((f y - f x)^2) ≠ 0 := by
    intro x y hxy
    unfold f
    rw [← sum_sub_distrib]
    simp_rw [← sub_smul]
    rw [frame_square he]
    exact modular_distance hb hh hxy.symm
  have hinj : Function.Injective f := by
    intro x y h
    by_contra hn
    exact hsep hn (by rw [h];simp)
  refine ⟨univ.image f,?_,?_⟩
  · rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin,Module.card_eq_pow_finrank (K:=ZMod p) (V:=L),ZMod.card]
    exact hsize
  · intro x hx y hy h
    obtain ⟨x,-,rfl⟩ := mem_image.mp hx
    obtain ⟨y,-,rfl⟩ := mem_image.mp hy
    exact hsep (fun heq => h (congrArg f heq))

variable {H : Type*} [Field H] [Algebra H L] [Algebra (ZMod p) H]
    [IsScalarTower (ZMod p) H L]

theorem lifted_code (S : H →ₗ[ZMod p] ZMod p) (hs : Function.Surjective S)
    (T : L →ₗ[H] H) (ht : Function.Surjective T)
    (ha : 6 ≤ finrank (ZMod p) L) (hp : finrank (ZMod p) L ^ 10 < p)
    (X : Finset L) : Trace.SeparatedCode T X := by
  let P := S.comp (T.restrictScalars (ZMod p))
  obtain ⟨W,hw,hsep⟩ := prime_box P ((hs.comp ht) 1) ha hp
  refine ⟨fun _ => W,?_,?_⟩
  · intro _ x hx y hy hxy h
    exact hsep _ hx _ hy hxy (show S (T ((y-x)^2)) = 0 by rw [h,map_zero])
  · apply Function.Embedding.nonempty_of_card_le
    change Fintype.card X ≤ Fintype.card (Fin 3 → W)
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe]
    exact (card_le_univ _).trans hw

theorem trace_code [FiniteDimensional (ZMod p) H] [Algebra.IsSeparable (ZMod p) H]
    [FiniteDimensional H L] (hn : (finrank H L : H) ≠ 0)
    (ha : 6 ≤ finrank (ZMod p) L) (hp : finrank (ZMod p) L ^ 10 < p)
    (X : Finset L) : Trace.SeparatedCode (Trace.meanTrace H) X := by
  apply lifted_code _ (Algebra.trace_surjective (ZMod p) H) _ _ ha hp X
  exact fun a => ⟨algebraMap H L a,Trace.mean_base hn a⟩

end Turaudit.Box
