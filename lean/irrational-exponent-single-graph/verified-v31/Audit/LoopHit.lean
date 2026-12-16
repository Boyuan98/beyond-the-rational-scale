module

public import Audit.LoopMap
public import Audit.Available

/-! Construct the ordinary (non-induced) copy. The ambient host can
have any vertex type and need not have been bipartite to begin with. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset SimpleGraph
open scoped Classical
variable {X I W : Type*} {n : ℕ} {E : Fin (n+1) → Edge X I}
    {S : Finset (Edge X I)} {C : Paint X I} {N : X → Finset I}
    {G : SimpleGraph W} {f : X ⊕ I → W}

structure Into (N : X → Finset I) (G : SimpleGraph W) (f : X ⊕ I → W) : Prop where
  inj : Function.Injective f
  hit : ∀ x, ∀ j ∈ N x, G.Adj (f (.inl x)) (f (.inr j))

/-- X and I may both equal W. Only the vertices that the surviving
pairs use must have disjoint, individually injective images. -/
inductive Used (S : Finset (Edge X I)) : X ⊕ I → Prop where
  | row {e : Edge X I} (he : e ∈ S) (a b : Bool) : Used S (.inl (e.row a b))
  | z {e : Edge X I} (he : e ∈ S) : Used S (.inl e.z)
  | base {e : Edge X I} (he : e ∈ S) (a : Option Bool) : Used S (.inr (bases e a))
  | wit {e : Edge X I} (he : e ∈ S) (b : Bool) : Used S (.inr (e.wit b))

structure Panel (N : X → Finset I) (G : SimpleGraph W) (f : X ⊕ I → W)
    (S : Finset (Edge X I)) : Prop where
  inj : ∀ {p q}, Used S p → Used S q → f p=f q → p=q
  hit : ∀ x, ∀ j ∈ N x, G.Adj (f (.inl x)) (f (.inr j))

theorem Into.panel (hu : Into N G f) : Panel N G f S :=
  ⟨fun _ _ h => hu.inj h,hu.hit⟩

theorem live (h : Trip S E) (a : R0.Pt n ⊕ R0.Ln n) :
    Used S (Sum.map (pts E) (lns E) a) := by
  rcases a with (⟨b,i⟩|i)|(a|j)
  · exact .row (h.inside i) _ _
  · exact .z (h.inside i)
  · exact .base (h.inside 0) _
  · exact .wit (h.inside j.val.2) _

theorem reads (hn : R0.Legal n) (hs : ∀ e ∈ S, StepOn N e) (h : Trip S E) :
    ∀ x j, R0.inc x j → lns E j ∈ N (pts E x) := by
  rintro (⟨b,i⟩|i) (a|j) he
  · change some (R0.side i) = a at he
    subst a
    rw [lns,← fixed h hn i]
    exact (hs _ (h.inside i)).rb _ _
  · obtain ⟨rfl,hi⟩ := (show b=j.val.1 ∧ R0.covers j.val.2 i from he)
    rcases hi with hi|hi
    · subst i
      exact (hs _ (h.inside j.val.2)).rw _ _
    · subst i
      rw [pts,← (follows h hn j.val.2).2.2]
      exact (hs _ (h.inside j.val.2)).rw _ _
  · change none=a at he
    subst a
    rw [lns,← fixed h hn i]
    exact (hs _ (h.inside i)).zc
  · change i=j.val.2 at he
    subst i
    exact (hs _ (h.inside j.val.2)).zw _

def ordinary (hn : R0.Legal n) (hu : Panel N G f S) (hc : ∀ e ∈ S, Painted C e)
    (hs : ∀ e ∈ S, StepOn N e) (h : Trip S E) : (Inc.graph (Glue.small hn).inc).Copy G where
  toHom := ⟨f ∘ Sum.map (pts E) (lns E),by
    rintro (x|j) (y|k) e
    · exact False.elim e
    · exact hu.hit _ _ (reads hn hs h x k e)
    · exact (hu.hit _ _ (reads hn hs h y j e)).symm
    · exact False.elim e⟩
  injective' := fun {p q} e => (pts_inj hc h).sumMap (lns_inj hc h)
    (hu.inj (live h p) (live h q) e)

def terminal (f : X ⊕ I → W) (e : Edge X I) (b : Bool) : Fin 3 → W :=
  ![f (.inl (e.row false b)),f (.inl (e.row true b)),f (.inl e.z)]

theorem ordered (hn : R0.Legal n) (hu : Panel N G f S) (hc : ∀ e ∈ S, Painted C e)
    (hs : ∀ e ∈ S, StepOn N e) (h : Trip S E) (i : Fin 3) :
    ordinary hn hu hc hs h (.inl ((Glue.small hn).tag i)) =
      terminal f (E (Fin.last n)) false i := by
  have hl : R0.side (Fin.last n)=true := by simp [R0.side,hn.2]
  have hx := (follows h hn (Fin.last n)).2.2
  rw [R0.last_after,hl] at hx
  fin_cases i
  · change f (.inl ((E 0).row (R0.side 0) false)) =
      f (.inl ((E (Fin.last n)).row false false))
    rw [← hx]
    rfl
  · change f (.inl ((E (Fin.last n)).row (R0.side (Fin.last n)) false)) =
      f (.inl ((E (Fin.last n)).row true false))
    rw [hl]
  · rfl

end Turaudit.Pairing
