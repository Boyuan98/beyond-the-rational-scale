module

public import Audit.SuitableLocal
public import Audit.CertBatch

/-! The remaining model-side counting statement takes an ordinary finite field plane, two normalized lists and a marked line. No graph, host parameter or field embedding is part of that statement. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Suitable
open Finset Vectors Symbols Catalog Matrix
open scoped Classical
variable {K P L : Type} [Field K] {M : Model} {C : Set Model} {b : ℕ}
    {x : P → Vec K} {j : L → Vec K}
    {S S' : Finset P} {T T' : Finset L} {F F' : Finset (Fact K)}

structure Flag (C : Set Model) (b : ℕ) where
  K : Type
  P : Type
  L : Type
  [field : Field K]
  [finite : Fintype K]
  [points : Fintype P]
  [lines : Fintype L]
  x : P → Vec K
  j : L → Vec K
  l : L
  px : Faithful x
  lj : Faithful j
  pn : ∀ i, Vectors.Normal (x i)
  ln : ∀ i, Vectors.Normal (j i)
  ok : Compatible C b x j

attribute [instance] Flag.field Flag.finite Flag.points Flag.lines

def Flag.hits (A : Flag C b) := univ.filter (fun i => A.j A.l ⬝ᵥ A.x i=0)

def records (C : Set Model) (b : ℕ) : Relation := fun q n m t =>
  ∃ A : Flag C b, q=Fintype.card A.K ∧ n=Fintype.card A.P ∧ m=Fintype.card A.L ∧
    t=A.hits.card

variable [Fintype K] [Fintype P] [Fintype L]

def flag (px : Faithful x) (lj : Faithful j) (pn : ∀ i, Vectors.Normal (x i))
    (ln : ∀ i, Vectors.Normal (j i)) (ok : Compatible C b x j) (l : L) : Flag C b where
  K := K
  P := P
  L := L
  x := x
  j := j
  l := l
  px := px
  lj := lj
  pn := pn
  ln := ln
  ok := ok

theorem direct (px : Faithful x) (lj : Faithful j) (pn : ∀ i, Vectors.Normal (x i))
    (ln : ∀ i, Vectors.Normal (j i)) (ok : Compatible C b x j) (l : L) :
    records C b (Fintype.card K) (Fintype.card P) (Fintype.card L)
      (GeoMix.onCount (reps px lj) l) :=
  ⟨flag px lj pn ln ok l,rfl,rfl,rfl,rfl⟩

theorem opposite (px : Faithful x) (lj : Faithful j) (pn : ∀ i, Vectors.Normal (x i))
    (ln : ∀ i, Vectors.Normal (j i)) (ok : Compatible C b j x) (i : P) :
    records C b (Fintype.card K) (Fintype.card L) (Fintype.card P)
      (GeoMix.onCount (reps px lj).dual i) := by
  refine ⟨flag lj px ln pn ok i,rfl,rfl,rfl,congrArg Finset.card ?_⟩
  change univ.filter (fun l => j l ⬝ᵥ x i=0)=univ.filter (fun l => x i ⬝ᵥ j l=0)
  exact filter_congr fun l _ => by rw [dotProduct_comm]

end Turaudit.Suitable
