module

public import Audit.CatalogResult

/-! A finite batch contains only label comparisons. Names in that batch must be distinct, and every world carries nonzero values, with the extension outside the batch immaterial. Equality of labels is used only in the forward direction. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
abbrev Labels (U Z : Type) := Bool → U × U → Z
abbrev Atom (U : Type) := Bool × (U × U) × (U × U)

structure World (U : Type) where
  M : Model
  X : U → M.K
  nz : ∀ x, X x≠0

variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}

def World.diff (w : World U) (p : U × U) := w.X p.1-w.X p.2
def World.ratio (w : World U) (p : U × U) := w.X p.1/w.X p.2

def World.eval (w : World U) (b : Bool) (p : U × U) :=
  if b then w.ratio p else w.diff p

def Matches (f : Labels U Z) (w : World U) (a : Atom U) :=
  (w.X a.2.1.1=w.X a.2.2.1 → a.2.1.1=a.2.2.1) ∧
  (f a.1 a.2.1=f a.1 a.2.2 → w.eval a.1 a.2.1=w.eval a.1 a.2.2)

def Meets (f : Labels U Z) (w : World U) (S : Finset (Atom U)) :=
  ∀ a∈S, Matches f w a

def Cons (f : Labels U Z) (m : ℕ) :=
  ∀ S : Finset (Atom U), S.card ≤ m → ∃ w, Meets f w S

def Cost (f : Labels U Z) (n : ℕ) (P : World U → Prop) :=
  ∃ S : Finset (Atom U), S.card ≤ n ∧ ∀ w, Meets f w S → P w

theorem Cost.weaken (h : Cost f n P) (hn : n≤m) : Cost f m P := by
  obtain ⟨s,hs,hp⟩ := h
  exact ⟨s,hs.trans hn,hp⟩

theorem Cost.map (h : Cost f n P) (hp : ∀ w, P w → Q w) : Cost f n Q := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,hs,fun w hw => hp _ (he w hw)⟩

theorem Cost.both (h : Cost f n P) (h' : Cost f m Q) :
    Cost f (n+m) (fun w => P w ∧ Q w) := by
  obtain ⟨s,hs,he⟩ := h
  obtain ⟨t,ht,hu⟩ := h'
  exact ⟨s∪t,(card_union_le _ _).trans (Nat.add_le_add hs ht),fun w hw =>
    ⟨he w (fun a ha => hw a (mem_union_left _ ha)),hu w (fun a ha => hw a (mem_union_right _ ha))⟩⟩

theorem Cost.realize (h : Cost f n P) (hc : Cons f m) (hn : n≤m) : ∃ w, P w := by
  obtain ⟨s,hs,he⟩ := h
  obtain ⟨w,hw⟩ := hc s (hs.trans hn)
  exact ⟨w,he w hw⟩

theorem Cost.empty (h : ∀ w, P w) : Cost f n P :=
  ⟨∅,by simp,fun w _ => h w⟩

theorem Cost.pair (h : f b p=f b q) :
    Cost f 1 (fun w => w.eval b p=w.eval b q) :=
  ⟨{(b,p,q)},le_of_eq (card_singleton _),fun _ hw =>
    (hw (b,p,q) (mem_singleton_self _)).2 h⟩

theorem Cost.ne (h : x≠y) : Cost f 1 (fun w => w.X x≠w.X y) :=
  ⟨{(false,(x,x),(y,y))},le_of_eq (card_singleton _),fun _ hw e =>
    h ((hw (false,(x,x),(y,y)) (mem_singleton_self _)).1 e)⟩

end Turaudit.Compare
