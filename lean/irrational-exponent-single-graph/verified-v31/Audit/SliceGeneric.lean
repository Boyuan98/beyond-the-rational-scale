module

public import Audit.SliceKnown
public import Audit.QECard

/-! No Bézout bound or dimension theorem is used. An infinite fibre produces too many algebraically independent parameters by direct interpolation on disjoint orbits. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Slice
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n : ℕ} [NeZero k] {K F : Type} [Field K] [Field F] [Algebra F K]

theorem generic [CharZero K] [IsAlgClosed K] (hr : Room F K)
    (a : Param k n → K) (ha : AlgebraicIndependent F a) (N : ℕ)
    (hN : 7*k+117<N) (hn : N*k≤n) : Good a := by
  intro b hd m
  by_contra hi
  obtain ⟨x,y,hp,hb,hg⟩ := sample (supply hr hd hi) ha N
  obtain ⟨s,hs,hx,he,hy⟩ := generator F x y hp
  have ht := necessity s (fun i => imageOf (b ∘ Sum.inl) (x i)) hx
    (fun i j u h => hb i j ⟨u,h⟩) a (by rwa [Fintype.card_fin]) he
    (Function.uncurry y) hy hg
  rw [Fintype.card_prod,Fintype.card_unit,mul_one,Fintype.card_fin] at ht
  omega

theorem specialize (k n : ℕ) [NeZero k] (N : ℕ)
    (hN : 7*k+117<N) (hn : N*k≤n) :
    ∃ (a : Param k n → ℤ) (p : ℕ), ∀ (L : Type) [Field L] [IsAlgClosed L],
      p<ringChar L → Good (Int.castRingHom L ∘ a) := by
  apply Freedom.specialize (uniform k n)
  intro a ha
  have hr : Room ℚ (Big ℚ) := by
    convert big ℚ using 1
    exact Subsingleton.elim _ _
  exact generic hr a ha N hN hn

end Turaudit.Slice
