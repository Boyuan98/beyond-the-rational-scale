module

public import Audit.Dyadic
public import Audit.RectFinite

/-! A finite profile for one of the three successive subgraphs in §13. The two degree caps need not be attained. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W]

def Sub (I J : Reln W) := ∀ x y, I x y → J x y

structure Table (s : Scale) (J : Reln W) (H D : ℕ) (h g c : ℝ) : Prop where
  ptr : ∀ i, deg (rev J) i ≤ H
  row : ∀ x, deg J x ≤ D
  Hval : Exact s H h
  Dval : Exact s D g
  E : Exact s (edges J) (h+g+c)
  P : Up s (order (rev J)) (g+c+2*s.ε)
  R : Up s (order J) (h+c+2*s.ε)

structure Inputs (s : Scale) (J : Reln W) (b : ℕ) : Prop where
  binsOK : Up s (bins (Fintype.card W)) s.ε
  blocks : Up s (4*b+2) s.ε
  colour : ((8:ℝ)^(4*b+7))^2 ≤ s.N^s.ε
  row : ∀ x, Up s (deg J x) (1+s.ε)
  ptr : ∀ i, Up s (deg (rev J) i) (1+s.ε)
  cube : ∀ {I : Reln W} {a d : ℝ}, Sub I J → Up s (edges I) a →
    (∀ x, Up s (deg I x) d) → (∀ x, Up s (deg (rev I) x) d) →
    Up s (cubic I) (a+2*d+s.ε) ∧ Up s (cubic (rev I)) (a+2*d+s.ε)
  force : ∀ {I : Reln W} {H D A B : ℕ}, Sub I J → (∀ i, deg (rev I) i ≤ H) →
    (∀ x, deg I x ≤ D) → D ≤ H → B ≤ A → 1 ≤ H → Up s H 2 →
    Force (order (rev I)) (edges I) (cycles I) (paths (rev I)) H D b A B (s.N^(2*s.ε))

variable {s : Scale} {I J : Reln W} {H D b : ℕ} {h g c : ℝ}

omit [Fintype W] in
theorem Sub.dual (h : Sub I J) : Sub (rev I) (rev J) := fun x y => h y x

omit [Fintype W] in
theorem Sub.trans {K : Reln W} (hh : Sub I J) (ht : Sub J K) : Sub I K :=
  fun x y hx => ht _ _ (hh x y hx)

theorem Inputs.restrict (he : Inputs s J b) (hi : Sub I J) : Inputs s I b where
  binsOK := he.binsOK
  blocks := he.blocks
  colour := he.colour
  row x := (he.row x).sub (deg_mono hi x)
  ptr x := (he.ptr x).sub (deg_mono hi.dual x)
  cube hs := he.cube (hs.trans hi)
  force hs := he.force (hs.trans hi)

theorem Table.dual (t : Table s J H D h g c) : Table s (rev J) D H g h c := by
  exact ⟨t.row,t.ptr,t.Dval,t.Hval,by rw [edges_rev,add_comm g h];exact t.E,t.R,t.P⟩

theorem Table.nonneg (t : Table s J H D h g c) : -4*s.ε ≤ c := by
  have hc := (t.E.lo.sub (simple J)).compare (t.R.mul t.P)
  linarith

theorem Table.pts (t : Table s J H D h g c) :
    Up s (paths (rev J)) (h+2*g+c) := by
  exact (t.E.hi.mul t.Dval.hi).sub
    ((Nat.le_add_right _ _).trans (upper _ t.row)) |>.relax (by linarith)

theorem Table.path_lower (t : Table s J H D h g c) (hg : 6*s.ε < g) :
    Down s (paths (rev J)) (h+2*g+c-4*s.ε) := by
  have hu := (t.E.lo.pow 2).div (lower J) t.R (c:=h+2*g+c-2*s.ε)
    (by push_cast; linarith)
  exact hu.keep le_rfl t.E.hi (by linarith [s.ep]) (by linarith [s.ep])

end Turaudit.Rect
