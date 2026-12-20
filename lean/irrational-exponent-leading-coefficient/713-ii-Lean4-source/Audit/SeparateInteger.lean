module

public import Audit.SeparateUniform
public import Audit.SeparateGeneric

/-! A single integer system simultaneously supplies the line slices and separation of two arbitrary, possibly different, levels. Its degree and characteristic cutoffs precede all finite-field choices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Separation
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n d N : ℕ} {R S K F : Type} [CommRing R] [CommRing S] [Field K] [Field F] [Algebra F K]
variable [NeZero k] {b : Pair k K} {a : Param k n → K}
    {π : Fin d → Coord k} {c : Bool}

theorem separates [IsAlgClosed K] [CharZero K] (hr : Room F K)
    (ha : AlgebraicIndependent F a) (hd : 0<d)
    (hk : d+117=Fintype.card (Coord k)) (hN : Fintype.card (Shared k)<N) (hn : N*2*k≤n) :
    Separates d a := by
  intro b hb π
  obtain ⟨p,hp,h₁⟩ := generic (π:=π) (c:=false) hr ha hb hd hk hN hn
  obtain ⟨q,hq,h₂⟩ := generic (π:=π) (c:=true) hr ha hb hd hk hN hn
  refine ⟨p*q,mul_ne_zero hp hq,?_⟩
  rintro y (h|h)
  · rw [map_mul,h₁ _ h,zero_mul]
  rw [map_mul,h₂ _ h,mul_zero]

def Chosen (a : Param k n → ℤ) (p : ℕ) :=
  ∀ (L : Type) [Field L] [IsAlgClosed L], p<ringChar L →
    Slice.Good (Int.castRingHom L ∘ a) ∧ Separates (2*k-117) (Int.castRingHom L ∘ a)

theorem choose (hk : 118≤k) : ∃ (n : ℕ) (a : Param k n → ℤ) (p : ℕ), Chosen a p := by
  let N := Fintype.card (Shared k)+7*k+118
  let n := N*2*k
  refine ⟨n,?_⟩
  apply Freedom.specialize (uniform k n (2*k-117))
  intro a ha
  have hr : Room ℚ (Big ℚ) := by
    convert big ℚ using 1
    exact Subsingleton.elim _ _
  have he : 2*k-117+117=Fintype.card (Coord k) := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    omega
  exact ⟨Slice.generic hr a ha N (by unfold N;omega) (by unfold n;nlinarith),
    separates hr ha (by omega) he (by unfold N;omega : Fintype.card (Shared k)<N) le_rfl⟩

theorem Chosen.sliced {a : Param k n → ℤ} {p : ℕ} (h : Chosen a p) : RichLine.Sliced a p :=
  fun L _ _ hl => (h L hl).1

end Turaudit.Separation
