module

public import Audit.HighFinish

/-! Ordered steps and their exact pairing map. The four pole coordinates and the common third point remain part of the edge instance. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Steps
open Finset SimpleGraph Pairing Cubic Rect High
open scoped Classical
structure Step (W : Type*) where
  q : Colour.Tuple W W
  i : W
  c : W
  x : W
  y : W

variable {W : Type*} {e : Edge W W} {S : Finset (Step W)} {u v : Step W}

def row (u : Step W) (b : Bool) := if b then u.y else u.x
def base (q : Colour.Tuple W W) (b : Bool) := if b then q.B else q.A
def triple (u : Step W) : Tri W := (u.x,u.y,u.q.z)
def commonKey (u : Step W) := (u.q,u.c)
def link (p : Step W × Step W) : Edge W W :=
  ⟨p.1.q.v,p.1.q.z,p.1.c,base p.1.q,fun b => if b then p.2.i else p.1.i,
    fun a b => if b then row p.2 a else row p.1 a⟩

def part (e : Edge W W) (b : Bool) : Step W :=
  ⟨pole e,e.wit b,e.c,e.row false b,e.row true b⟩

theorem row_part (e : Edge W W) (a b : Bool) : row (part e b) a=e.row a b := by
  cases a <;> rfl

theorem base_part (e : Edge W W) (a : Bool) : base (pole e) a = e.base a := by
  cases a <;> rfl

theorem read_first (u v : Step W) : part (link (u,v)) false = u := rfl

theorem read_second (h : commonKey u = commonKey v) : part (link (u,v)) true = v := by
  obtain ⟨hh,he⟩ := Prod.mk.inj h
  change Step.mk u.q v.i u.c v.x v.y = v
  rw [hh,he]

theorem link_read (e : Edge W W) : link (part e false,part e true) = e := by
  have h₁ : base (pole e) = e.base := funext (base_part e)
  have h₂ : (fun b : Bool => if b then e.wit true else e.wit false)=e.wit := by
    funext b
    cases b <;> rfl
  have h₃ : (fun a b : Bool => if b then row (part e true) a else row (part e false) a) = e.row := by
    funext a b
    cases b <;> exact row_part _ _ _
  unfold link
  dsimp only
  rw [show (part e false).q = pole e from rfl,h₁,h₃]
  change Edge.mk e.v e.z e.c e.base (fun b => if b then e.wit true else e.wit false) e.row = e
  rw [h₂]

def raw (S : Finset (Step W)) := (FinCount.twins S commonKey).image link

theorem mem_raw : e ∈ raw S ↔ ∀ b, part e b ∈ S := by
  constructor
  · intro h b
    obtain ⟨⟨u,v⟩,hy,rfl⟩ := mem_image.mp h
    obtain ⟨⟨hu,hv⟩,hh⟩ := FinCount.twins_mem.mp hy
    cases b
    · exact hu
    · rwa [read_second hh]
  · intro h
    exact mem_image.mpr ⟨(part e false,part e true),FinCount.twins_mem.mpr ⟨⟨h _,h _⟩,rfl⟩,link_read e⟩

theorem inject_link {p q : Step W × Step W} (hp : commonKey p.1 = commonKey p.2)
    (hq : commonKey q.1 = commonKey q.2) (he : link p = link q) : p=q := by
  apply Prod.ext
  · exact congrArg (fun e => part e false) he
  · exact (read_second hp).symm.trans ((congrArg (fun e => part e true) he).trans (read_second hq))

theorem raw_card (S : Finset (Step W)) : (raw S).card=(FinCount.twins S commonKey).card :=
  card_image_of_injOn fun _ hp _ hq =>
    inject_link (FinCount.twins_mem.mp hp).2 (FinCount.twins_mem.mp hq).2

def valid (e : Edge W W) := e.wit false ≠ e.wit true ∧
  e.row false false ≠ e.row false true ∧ e.row true false ≠ e.row true true
def retained (S : Finset (Step W)) := (raw S).filter valid

end Turaudit.Steps
