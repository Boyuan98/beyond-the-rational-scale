module

public import Audit.SeparateCost
public import Audit.SeparateDependent

/-! Generic exclusion of a dense projection. Two orbits give two independent value rows. A shared orbit instead imposes a nontrivial polynomial relation on that input. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Separation
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n d N : ℕ} {R S K F : Type} [CommRing R] [CommRing S] [Field K] [Field F] [Algebra F K]
variable [NeZero k] {b : Pair k K} {a : Param k n → K}
    {π : Fin d → Coord k} {c : Bool}

theorem different {z : Input k K} (h : Fits a b false z) {e e' : Bool}
    (hm : Meets (read (out b z e)) (read (out b z e'))) : e=e' := by
  have he : ¬Meets (read (out b z false)) (read (out b z true)) :=
    fun ht => h.2 ((collision_iff (fun i => (h.1 i).1)).mpr ht)
  cases e <;> cases e'
  · rfl
  · exact (he hm).elim
  · exact (he hm.symm).elim
  rfl

theorem generic [IsAlgClosed K] [CharZero K] (hr : Room F K)
    (ha : AlgebraicIndependent F a) (hb : Valid b) (hd : 0<d)
    (hk : d+117=Fintype.card (Coord k)) (hN : Fintype.card (Shared k)<N) (hn : N*2*k≤n) :
    QE.Thin (part n π c K (Sum.elim a b)) := by
  by_contra h
  obtain ⟨z,y,hz,ht,hi⟩ := sample (supply hd hr hb.1 h) ha N
  have he : N*Fintype.card (Coord k)=N*d+N*117 := by rw [←hk,Nat.mul_add]
  cases c
  · have hf : Apart (instanceAt b z ∘ id) := by
      rintro ⟨i,e⟩ ⟨j,e'⟩ t h
      have hij := ht i j ⟨e,e',t,h⟩
      subst j
      exact Prod.ext rfl (different (hz i).1 ⟨t,h⟩)
    have hv := account hz (fun i => range_cost F (vals b) (z i)) hi id hf
      (by rwa [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool])
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hv
    omega
  let g := fun i : Fin N => (i,false)
  have hf : Apart (instanceAt b z ∘ g) := fun i j t h => ht i j ⟨false,false,t,h⟩
  have hu := account hz (fun i => saves_one hb.2 (show Collision b (z i) from (hz i).1.2) F)
    hi g hf (by rw [Fintype.card_fin];nlinarith)
  rw [Fintype.card_fin,Nat.mul_sub,Nat.mul_one] at hu
  omega

end Turaudit.Separation
