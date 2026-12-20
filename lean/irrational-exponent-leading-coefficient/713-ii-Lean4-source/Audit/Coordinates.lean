module

public import Audit.Projection
public import Audit.Arithmetic

/-! Once the visible degree is the full degree, the trace coordinates
are bijective. A zero initial segment then gives the exact cardinality bound. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Trace
open Module Finset
variable {F L : Type*} [Field F] [Field L] [Algebra F L] {s : ℕ}
  {σ : L ≃ₐ[F] L} {g : Fin s → F} {z : Fin s → L}

theorem outside {x : L} {a : F} (ha : a ≠ 1)
    (h : σ x = a • x) : meanTrace F x = 0 := by
  have htr : meanTrace F (σ x) = meanTrace F x := by
    simp only [meanTrace,LinearMap.smul_apply,Algebra.trace_eq_of_algEquiv]
  rw [h,map_smul,smul_eq_mul] at htr
  have he : (a-1)*meanTrace F x = 0 := by rw [sub_mul,htr,one_mul,sub_self]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ha)

theorem orthogonal (hn : (finrank F L : F) ≠ 0)
    (hg : Function.Injective g) (hg0 : ∀ i, g i ≠ 0) (hz : ∀ i, z i ≠ 0)
    (heig : ∀ i, σ (z i) = algebraMap F L (g i)*z i)
    (i j : Fin s) : meanTrace F (z i/z j) = if i = j then 1 else 0 := by
  split
  · next h =>
      subst j
      rw [div_self (hz i)]
      simpa using mean_base hn 1
  · next h =>
      apply outside (σ:=σ) (a := g i/g j)
      · exact fun he => h (hg ((div_eq_iff (hg0 j)).mp he |>.trans (one_mul _)))
      rw [map_div₀,heig,heig,Algebra.smul_def,map_div₀]
      exact mul_div_mul_comm _ _ _ _

def coord (F : Type*) [Field F] [Algebra F L] (z : Fin s → L) (x : L) :=
  fun i => meanTrace F (x/z i)

theorem all_coordinates (hn : (finrank F L : F) ≠ 0)
    (hg : Function.Injective g) (hg0 : ∀ i, g i ≠ 0) (hz : ∀ i, z i ≠ 0)
    (heig : ∀ i, σ (z i) = algebraMap F L (g i)*z i) :
    Function.Surjective (coord F z) := by
  intro w
  refine ⟨∑ i, algebraMap F L (w i)*z i,?_⟩
  funext j
  unfold coord
  simp only [div_eq_mul_inv,sum_mul,map_sum]
  have hterm : ∀ i, meanTrace F (algebraMap F L (w i)*z i*(z j)⁻¹) =
      if i=j then w i else 0 := by
    intro i
    rw [mul_assoc,← div_eq_mul_inv,← Algebra.smul_def,map_smul,
      orthogonal hn hg hg0 hz heig i j,smul_eq_mul]
    split <;> simp
  simp [hterm]

theorem coordinates_inj [Fintype L] [Fintype F]
    (hs : s = finrank F L) (hn : (finrank F L : F) ≠ 0)
    (hg : Function.Injective g) (hg0 : ∀ i, g i ≠ 0) (hz : ∀ i, z i ≠ 0)
    (heig : ∀ i, σ (z i) = algebraMap F L (g i)*z i) :
    Function.Injective (coord F z) := by
  have hc : Fintype.card L = Fintype.card (Fin s → F) := by
    rw [Module.card_eq_pow_finrank (K:=F), Fintype.card_fun,Fintype.card_fin,hs]
  exact ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨all_coordinates hn hg hg0 hz heig,hc⟩).1

theorem tail_card [Fintype F] {d : ℕ} {S : Finset L}
    (hinj : Function.Injective (coord F z))
    (hzero : ∀ x ∈ S, ∀ i : Fin s, i.val < d → coord F z x i = 0) :
    S.card ≤ Fintype.card F ^ (s-d) := by
  let last : Fin (s-d) → Fin s := fun i => ⟨i.val+d,by omega⟩
  let key := fun x : S => fun i => coord F z x.val (last i)
  have hkey : Function.Injective key := by
    intro x y h
    apply Subtype.ext
    apply hinj
    funext i
    by_cases hi : i.val < d
    · rw [hzero x x.property i hi,hzero y y.property i hi]
    let j : Fin (s-d) := ⟨i.val-d,by omega⟩
    have he : last j = i := Fin.ext (Nat.sub_add_cancel (le_of_not_gt hi))
    rw [← he]
    exact congrFun h j
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin]
    using Fintype.card_le_of_injective key hkey

end Turaudit.Trace
