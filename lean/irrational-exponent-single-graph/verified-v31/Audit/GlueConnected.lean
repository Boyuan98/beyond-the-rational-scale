module

public import Audit.Glue

/-! Connectivity under three-terminal substitution. Every new vertex
is joined to the first terminal of its own copy. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Glue
open SimpleGraph
open scoped Classical
variable {P L U V E : Type*} (B : Block U V) (J : P → L → Prop)
  (a : E → Fin 3 → P) (ha : ∀ e, Function.Injective (a e))

abbrev graph := Inc.graph (inc B J a)

include ha

theorem point_path (e : E) (i : Fin 3) (u : U) :
    (graph B J a).Reachable (.inl (.inl (a e i))) (.inl (put B a e u)) := by
  rw [← put_tag B a e i]
  exact (B.conn (.inl (B.tag i)) (.inl u)).map (copy B J a ha e).toHom

theorem line_path (e : E) (i : Fin 3) (v : V) :
    (graph B J a).Reachable (.inl (.inl (a e i))) (.inr (line e v)) := by
  rw [← put_tag B a e i]
  exact (B.conn (.inl (B.tag i)) (.inr v)).map (copy B J a ha e).toHom

theorem travel (e : E) (i j : Fin 3) :
    (graph B J a).Reachable (.inl (.inl (a e i))) (.inl (.inl (a e j))) := by
  rw [← put_tag B a e j]
  exact point_path B J a ha e i _

theorem connected (p : P)
    (hp : ∀ q, (graph B J a).Reachable (.inl (.inl p)) (.inl (.inl q)))
    (hl : ∀ j, (graph B J a).Reachable (.inl (.inl p)) (.inr (.inl j))) :
    (graph B J a).Connected := by
  have reach : ∀ z, (graph B J a).Reachable (.inl (.inl p)) z := by
    rintro ((q|⟨e,u⟩)|(j|⟨e,v⟩))
    · exact hp q
    · rw [← put_inside B a e u]
      exact (hp _).trans (point_path B J a ha e 0 _)
    · exact hl j
    · exact (hp _).trans (line_path B J a ha e 0 v)
  have : Nonempty (Point P E B ⊕ Line L E V) := ⟨.inl (.inl p)⟩
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

omit ha

theorem extend_reach {W Y : Type*} {G : SimpleGraph W} {F : SimpleGraph Y}
    (f : W → Y) (hf : ∀ x y, G.Adj x y → F.Reachable (f x) (f y))
    {x y : W} (h : G.Reachable x y) : F.Reachable (f x) (f y) := by
  have h' := (reachable_iff_reflTransGen _ _).mp h
  clear h
  induction h' with
  | refl => exact .rfl
  | tail _ e ih => exact ih.trans (hf _ _ e)

end Turaudit.Glue
