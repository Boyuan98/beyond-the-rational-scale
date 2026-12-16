module

public import Audit.SeparateSupply

/-! Account once for the two arrays and levels. For each independent projected observation charge only its selected image or images, with a flexible number of input generators. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Separation
open Finset Level Freedom OrbitRows
open scoped Classical
variable {k n d N : ℕ} {R S K F : Type} [CommRing R] [CommRing S] [Field K] [Field F] [Algebra F K]
variable [NeZero k] {b : Pair k K} {a : Param k n → K}
    {π : Fin d → Coord k} {c : Bool}

omit [NeZero k] in
theorem known (D : IntermediateField F K) {z : Input k K} (e : Bool)
    (hb : ∀ i, b i∈D) (hz : ∀ i, z i∈D) : Known D (read (out b z e)) := by
  have hm (j : Fin k) (r : Fin 3) : out b z e j r∈D :=
    add_mem (hb _) (sum_mem fun i _ => mul_mem (hb _) (hz i))
  exact fun i => ⟨D.div_mem (hm i 0) (hm i 2),D.div_mem (hm i 1) (hm i 2)⟩

variable {z : Fin N → Input k K} {y : Fin N → Fin d → K} {H : Type} [Fintype H]

def instanceAt (b : Pair k K) (z : Fin N → Input k K) (w : Fin N × Bool) :=
  read (out b (z w.1) w.2)

theorem account [CharZero K] {u : ℕ} (h : ∀ i, Trial a b π c (z i) (y i))
    (hc : ∀ i, Cost F (vals b) u (Set.range (z i)))
    (hi : AlgebraicIndependent F (Sum.elim (Function.uncurry y) a))
    (g : H → Fin N × Bool) (hg : Apart (instanceAt b z ∘ g)) (hn : Fintype.card H*k≤n) :
    N*d+117*Fintype.card H ≤ Fintype.card (Shared k)+N*u := by
  obtain ⟨t,ht,hw⟩ := rectangle hc
  let s := vals b∪t
  have hb (i) : b i∈span F s := mem F (mem_union_left _ (mem_vals b i))
  have hz (i j) : z i j∈span F s := hw ⟨(i,j),rfl⟩
  have hm (i : H) : Known (span F s) ((instanceAt b z ∘ g) i) :=
    known _ (g i).2 hb (hz (g i).1)
  have he (i : H) (j : Fin 117) :
      energy a ((instanceAt b z ∘ g) i) j∈span F s := by
    change energy a (read (out b (z (g i).1) (g i).2)) j∈span F s
    rw [((h (g i).1).1.1 (g i).2).2]
    exact hb _
  have hy (i : Fin N × Fin d) : Function.uncurry y i∈span F s := by
    change y i.1 i.2∈span F s
    rw [←(h i.1).2]
    exact hz _ _
  have hv := necessity s _ hm hg a hn he _ hy hi
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hv
  rw [Fintype.card_fin] at ht
  exact hv.trans ((card_union_le _ _).trans (Nat.add_le_add (card_vals b) ht))

end Turaudit.Separation
