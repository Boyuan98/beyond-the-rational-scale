module

public import Audit.ProjectivePattern

/-! One fixed-length sample suffices for all candidate arrays and all levels. Passing to the full point set now permits poles, accounted for separately. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Level OrbitRows Separation
open scoped Classical
variable {k n m : ℕ} {K L R S : Type} [Field K] [Field L] [CommRing R] [CommRing S]

abbrev Sample (k m : ℕ) (R : Type) := Fin m → Columns k R

def Solution (f : Param k n → ℤ) (s : Sample k m K) (A : Maps k K) (t : Fin 117 → K) :=
  Regular A ∧ ∀ i, Test (Int.castRingHom K ∘ f) A t (s i)

def Unique [NeZero k] (f : Param k n → ℤ) (s : Sample k m K) :=
  ∀ (A B : Maps k K) (t u : Fin 117 → K),
    Solution f s A t → Solution f s B u → Equivalent (A 0) (B 0)

def imagesOf (g : R → S) (s : Sample k m R) : Sample k m S :=
  fun i j r => g (s i j r)

def inputs (k : ℕ) (τ : L ≃+* L) (v : Fin m → L × L) : Sample k m L :=
  fun i => column (twist τ (v i))

theorem send_inputs (g : L →+* K) (τ : L ≃+* L) (v : Fin m → L × L) (i : Fin m) :
    imagesOf g (inputs k τ v) i=tupleAt k τ g (v i) := by
  funext j r
  fin_cases r <;> simp [imagesOf,inputs,tupleAt,column,twist,PlaneModel.point,OrbitRows.via]

theorem sample [NeZero k] (f : Param k n → ℤ) :
    ∃ m : ℕ, ∀ {K L : Type} [Field K] [Field L] (g : L →+* K) (τ : L ≃+* L)
      (P : Finset (L × L)), P.Nonempty → Determined (Int.castRingHom K ∘ f) τ g P →
      ∃ v : Fin m → L × L, (∀ i, v i∈P) ∧ Unique f (imagesOf g (inputs k τ v)) := by
  obtain ⟨m,hm⟩ := BasisTest.sample (pattern f)
  refine ⟨m,?_⟩
  intro K L _ _ g τ P hp hd
  obtain ⟨p,hp⟩ := hp
  obtain ⟨r,hr⟩ := hm (fun p : ↥P => coords (tupleAt k τ g p.val)) ⟨p,hp⟩
  let v := fun i => (r i).val
  have he {A : Maps k K} {t : Fin 117 → K} (h : Solution f (imagesOf g (inputs k τ v)) A t) :
      Works (Int.castRingHom K ∘ f) τ g A t P := by
    refine ⟨h.1,?_⟩
    have ht (i : Fin m) : ∀ j, BasisTest.specialized
        (coords (tupleAt k τ g (r i).val)) (params A t) (pattern f j)=0 := by
      have hh := h.2 i
      rw [send_inputs] at hh
      exact fun j => (at_pattern ..).trans ((cleared_iff _ hh.1 _).mpr hh.2 j)
    intro z hz ho
    apply (cleared_iff _ ho _).mp
    exact fun j => (at_pattern ..).symm.trans (hr _ ht ⟨z,hz⟩ j)
  exact ⟨v,fun i => (r i).property,fun A B t u hA hB => hd A B t u (he hA) (he hB)⟩

end Turaudit.Projective
