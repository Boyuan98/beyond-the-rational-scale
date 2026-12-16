module

public import Audit.MatchMass

/-! From the physical right indices to words on the retained subtype. A single word already forms a matching among all pairs admitting it. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
open SimpleGraph Real Boards
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {N θ b₀ : ℝ}
    {V : Finset W} {x y z : ↥V × ↥V} {E : Finset (↥V × ↥V)} {w : Spell W}

def underlying (p : ↥V × ↥V) : W × W := (p.1.val,p.2.val)

omit [Fintype W] in
theorem underlying_inj (V : Finset W) : Function.Injective (underlying (V:=V)) :=
  fun _ _ he => Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Subtype.ext (Prod.mk.inj he).2)

def book (T : Tables s G q) (K : ℕ) (N : ℝ) (V : Finset W) (i : Bool) (p : ↥V × ↥V) :=
  available T K N i (underlying p)

theorem book_iff : w ∈ book T K N V i x ↔ Usable T K N i x.1.val x.2.val w := available_iff

theorem realizes (T : Tables s G q) (K : ℕ) (N : ℝ) (V : Finset W) (i : Bool) :
    Realizes (book T K N V i) (alphabet T K N V) i :=
  ⟨fun _ _ hw => book_iff.mp hw,fun _ _ hw => (sound (book_iff.mp hw).1).1.rainbow⟩

theorem matched (T : Tables s G q) (K : ℕ) (N : ℝ) (E : Finset (↥V × ↥V)) (i : Bool)
    (w : Spell W) : Independent (users (book T K N V i) E w) := by
  intro x hx y hy he
  have hu := word_mem.mp (book_iff.mp (on_filter.mp hx).2).1
  have hv := word_mem.mp (book_iff.mp (on_filter.mp hy).2).1
  rcases he with he|he
  · rw [he] at hu
    exact Prod.ext he (Subtype.ext (hu.one hv))
  · rw [he] at hu
    exact Prod.ext (Subtype.ext (hu.reverse hv)) he

theorem Independent.bound {A : Type*} [Fintype A] {I : Finset (A × A)}
    (h : Independent I) : I.card ≤ Fintype.card A := by
  rw [← card_univ]
  exact card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) fun _ hx _ hy he =>
    h _ hx _ hy (.inl he)

theorem right_bound (hb : Bounds N b₀ T) (hv : V ⊆ T.V) : (V.card:ℝ) ≤ high N := by
  have hs : V ⊆ T.indices .B := fun _ hx => Tables.right (T.inside (hv hx))
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (hb.index .B)

theorem Window.top_le (h : Window N θ K) : high N ≤ topSize N θ :=
  rpow_le_rpow_of_exponent_le h.one.le (add_le_add_right h.eps _)

theorem Window.value (h : Window N θ K) (hb : Bounds N b₀ T) (hv : V ⊆ T.V) :
    (Fintype.card (↥V):ℝ) ≤ topSize N θ := by
  rw [Fintype.card_coe]
  exact (right_bound hb hv).trans h.top_le

end Turaudit.Matching
