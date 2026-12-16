module

public import Audit.PairData

/-! §14.2. The options for C at fixed (v,i,z) are independent of
(A,x),(B,y). The proof uses the actual colour and blocking-set tests.
All remaining restrictions at this stage concern only the first two
choices and the fixed triple. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Colour
open Finset
open scoped Classical
variable {X I : Type*}

inductive Role where
  | first | second | third | witness
  deriving DecidableEq

structure Given (X I : Type*) where
  v : X
  i : I
  z : X

structure Rest (X I : Type*) where
  A : I
  B : I
  x : X
  y : X

structure Data (X I : Type*) where
  original : Given X I → Finset I
  red : I → Prop
  role : I → Role
  block : X → X → X → Finset I
  pass : Given X I → Rest X I → Prop

variable (D : Data X I) (g : Given X I) (p : Rest X I)

structure Core : Prop where
  accepted : D.pass g p
  a : D.role p.A = .first
  b : D.role p.B = .second
  i : D.role g.i = .witness
  blue : ∀ q ∈ D.block p.x p.y g.z, q ≠ g.i → ¬ D.red q

def allowed := (D.original g).filter fun c => D.red c ∧ D.role c = .third

/-- Write even the redundant exclusions explicitly before passing to a product. -/
def survives (c : I) : Prop :=
  Core D g p ∧ c ∈ D.original g ∧ D.red c ∧ D.role c = .third ∧
    c ≠ p.A ∧ c ≠ p.B ∧ c ≠ g.i ∧ c ∉ D.block p.x p.y g.z

theorem survives_iff (c : I) : survives D g p c ↔ Core D g p ∧ c ∈ allowed D g := by
  constructor
  · rintro ⟨h,ho,hr,hc,_⟩
    exact ⟨h,mem_filter.mpr ⟨ho,hr,hc⟩⟩
  · rintro ⟨h,u⟩
    obtain ⟨ho,hr,hc⟩ := mem_filter.mp u
    have hi : c ≠ g.i := by
      intro e
      have hr' := hc.symm.trans ((congrArg D.role e).trans h.i)
      cases hr'
    refine ⟨h,ho,hr,hc,?_,?_,hi,fun he => h.blue c he hi hr⟩
    · intro e
      cases hc.symm.trans ((congrArg D.role e).trans h.a)
    · intro e
      cases hc.symm.trans ((congrArg D.role e).trans h.b)

theorem replace_c {c c' : I} (h : survives D g p c) (hc : c' ∈ allowed D g) :
    survives D g p c' := (survives_iff D g p c').mpr ⟨((survives_iff D g p c).mp h).1,hc⟩

/-- A cut on the fixed triple, and an arbitrary projection cut on (g,p),
preserve every nonempty last-coordinate fibre. -/
def kept (bySize : ℕ → Prop) (retain : Given X I → Rest X I → Prop) (c : I) :=
  survives D g p c ∧ bySize (allowed D g).card ∧ retain g p

theorem projected_product (P : Finset (Rest X I))
    (bySize : ℕ → Prop) (retain : Given X I → Rest X I → Prop) :
    ((P ×ˢ D.original g).filter fun a => kept D g a.1 bySize retain a.2) =
      (P.filter fun p => Core D g p ∧ bySize (allowed D g).card ∧ retain g p) ×ˢ allowed D g := by
  ext ⟨p,c⟩
  simp only [mem_filter,mem_product,kept,survives_iff]
  constructor
  · rintro ⟨⟨hp,_⟩,⟨h,hc⟩,hs,hr⟩
    exact ⟨⟨hp,h,hs,hr⟩,hc⟩
  · rintro ⟨⟨hp,h,hs,hr⟩,hc⟩
    exact ⟨⟨hp,(mem_filter.mp hc).1⟩,⟨h,hc⟩,hs,hr⟩

/-- At fixed (v,A,B,z), the dyadic cuts on the number of (x,y)
and the number of witnesses must precede the last choice of C. -/
structure Tuple (X I : Type*) where
  v : X
  z : X
  A : I
  B : I

variable (q : Tuple X I) (pool : Finset (X × X))

def givenAt (i : I) : Given X I := ⟨q.v,i,q.z⟩
def restAt (xy : X × X) : Rest X I := ⟨q.A,q.B,xy.1,xy.2⟩

def rows (i : I) :=
  pool.filter fun xy => Core D (givenAt q i) (restAt q xy)

def options (i : I) := allowed D (givenAt q i)

def witnesses (U : Finset I) (cBin wBin : ℕ → Prop) :=
  U.filter fun i =>
    (options D q i).Nonempty ∧ cBin (options D q i).card ∧
    (rows D q pool i).Nonempty ∧ wBin (rows D q pool i).card

def Tset (U : Finset I) (cBin wBin tBin : ℕ → Prop) :=
  let S := witnesses D q pool U cBin wBin
  if tBin S.card then S else ∅

/-- If the two witnesses allow C, each ordered pair of row completions
is realised and the weight is the product of the two row counts. -/
def pairs (i j c : I) :=
  (pool ×ˢ pool).filter fun u =>
    survives D (givenAt q i) (restAt q u.1) c ∧ survives D (givenAt q j) (restAt q u.2) c

theorem pair_weight {i j c : I} (hi : c ∈ options D q i) (hj : c ∈ options D q j) :
    (pairs D q pool i j c).card = (rows D q pool i).card*(rows D q pool j).card := by
  rw [← card_product]
  apply congrArg Finset.card
  ext ⟨x,y⟩
  change c ∈ allowed D (givenAt q i) at hi
  change c ∈ allowed D (givenAt q j) at hj
  simp only [pairs,rows,mem_filter,mem_product,survives_iff,hi,hj,and_true]
  tauto

theorem width_mem (U : Finset I) (cBin wBin tBin : ℕ → Prop) (i : I)
    (hi : i ∈ Tset D q pool U cBin wBin tBin) : wBin (rows D q pool i).card := by
  unfold Tset at hi
  dsimp only at hi
  split at hi
  · exact (mem_filter.mp hi).2.2.2.2
  · simp at hi

theorem interval_weight (U : Finset I) (cBin tBin : ℕ → Prop) (w : ℕ)
    {i j c : I}
    (hi : i ∈ Tset D q pool U cBin (fun n => w ≤ n ∧ n < 2*w) tBin)
    (hj : j ∈ Tset D q pool U cBin (fun n => w ≤ n ∧ n < 2*w) tBin)
    (hi' : c ∈ options D q i) (hj' : c ∈ options D q j) :
    w^2 ≤ (pairs D q pool i j c).card ∧ (pairs D q pool i j c).card < (2*w)^2 := by
  have h : ∀ k ∈ Tset D q pool U cBin (fun n => w ≤ n ∧ n < 2*w) tBin,
      w ≤ (rows D q pool k).card ∧ (rows D q pool k).card < 2*w := by
    exact width_mem D q pool U cBin (fun n => w ≤ n ∧ n < 2*w) tBin
  rw [pair_weight D q pool hi' hj',sq,sq]
  exact ⟨Nat.mul_le_mul (h i hi).1 (h j hj).1,Nat.mul_lt_mul_of_lt_of_lt (h i hi).2 (h j hj).2⟩

end Turaudit.Colour
