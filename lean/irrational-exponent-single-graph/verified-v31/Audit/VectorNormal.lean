module

public import Audit.VectorTransfer

/-! Normalize a nonzero representative by its first nonzero coordinate. The vector remains proportional to the original one and the old incidence count is unchanged. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Vectors
open Finset PG Module Matrix
open scoped Classical
variable {K : Type} [Field K] {a b c d : Vec K}

def Normal (x : Vec K) :=
  x 0=1 ∨ (x 0=0 ∧ (x 1=1 ∨ (x 1=0 ∧ x 2=1)))

def pivot (x : Vec K) : Fin 3 := if x 0≠0 then 0 else if x 1≠0 then 1 else 2

def normVec (x : Vec K) := (x (pivot x))⁻¹ • x

theorem nz_pivot (h : a≠0) : a (pivot a) ≠ 0 := by
  unfold pivot
  split
  · assumption
  split
  · assumption
  intro h₂
  apply h
  funext i
  fin_cases i <;> simp_all

theorem normal_rel (h : a≠0) : Rel (normVec a) a :=
  ⟨_,inv_ne_zero (nz_pivot h),rfl⟩

theorem normalized (h : a≠0) : Normal (normVec a) := by
  have h₀ : normVec a (pivot a)=1 := inv_mul_cancel₀ (nz_pivot h)
  by_cases he : a 0=0
  · refine .inr ⟨by simp [normVec,he],?_⟩
    by_cases hf : a 1=0
    · exact .inr ⟨by simp [normVec,hf],by simpa [pivot,he,hf] using h₀⟩
    exact .inl (by simpa [pivot,he,hf] using h₀)
  exact .inl (by simpa [pivot,he] using h₀)

theorem Normal.ne (h : Normal a) : a≠0 := by
  intro he
  simp [Normal,he] at h

theorem faithful_norm {I : Type} {x : I → Vec K} (h : Faithful x) :
    Faithful (normVec ∘ x) := by
  refine ⟨fun i => (normalized (h.1 i)).ne,?_⟩
  exact fun i j he => h.2 _ _
    (((normal_rel (h.1 i)).symm.trans he).trans (normal_rel (h.1 j)))

theorem norm_inc (ha : a≠0) (hb : b≠0) : normVec a ⬝ᵥ normVec b=0 ↔ a ⬝ᵥ b=0 :=
  (normal_rel ha).dot (normal_rel hb)

end Turaudit.Vectors
