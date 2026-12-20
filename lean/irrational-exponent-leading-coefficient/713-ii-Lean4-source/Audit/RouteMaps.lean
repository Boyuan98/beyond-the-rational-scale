module

public import Audit.MatchHost

/-! Projection of a matching to its domain. Outside the domain the map is an arbitrary total extension, and all required comparisons and injectivity are restricted back to the domain. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Routing
open Selector Finset Transport Matching Boards Real Filter
open scoped Classical
variable {V : Type*} {A Z S : Finset V} {E F Y : Finset (V × V)} {N θ : ℝ}
    {C : Comp V} {i : Bool} {D : Finset (Finset (V × V))} {U : Bool → V → V} {T : V → V}
    {x y z : V}

def dom (E : Finset (V × V)) := E.image Prod.fst
def ran (E : Finset (V × V)) := E.image Prod.snd

theorem dom_iff : x ∈ dom E ↔ ∃ y, (x,y)∈E := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := on_image.mp h
    exact ⟨b,ha⟩
  · rintro ⟨y,hy⟩
    exact on_image.mpr ⟨(x,y),hy,rfl⟩

def lookup (E : Finset (V × V)) (x : V) : V :=
  if h : x ∈ dom E then Classical.choose (dom_iff.mp h) else x

theorem reads (hx : x∈dom E) : (x,lookup E x) ∈ E := by
  rw [lookup,dite_eq_left hx]
  exact Classical.choose_spec (dom_iff.mp hx)

theorem value (h : Independent E) (hp : (x,y)∈E) : lookup E x=y :=
  congrArg Prod.snd (h _ (reads (dom_iff.mpr ⟨_,hp⟩)) _ hp (.inl rfl))

theorem inj (h : Independent E) : Set.InjOn (lookup E) (dom E) :=
  fun _ hx _ hy he => congrArg Prod.fst (h _ (reads hx) _ (reads hy) (.inr he))

theorem size_dom (h : Independent E) : (dom E).card=E.card :=
  card_image_iff.mpr fun _ hx _ hy he => h _ hx _ hy (.inl he)

theorem read_pair (h : Compatible C i E) (hx : x∈dom E) (hy : y∈dom E) :
    C i x (lookup E x) y (lookup E y) := h _ (reads hx) _ (reads hy)

theorem colour_split [Fintype V] (h : off E) :
    ∃ F ⊆ E, E.card ≤ F.card*4 ∧ Disjoint (dom F) (ran F) := by
  let P := fun p : V×V => fun c : V → Bool => c p.1=false ∧ c p.2=true
  have hr (p) (hp : p∈E) : FinCount.localRequest (P p) 2 := by
    refine ⟨{p.1,p.2},fun x => decide (x=p.2),?_,?_⟩
    · simpa only [card_singleton] using card_insert_le p.1 ({p.2} : Finset V)
    · intro c hc
      have h₁ := hc p.1 (by simp)
      have h₂ := hc p.2 (by simp)
      simp only [P,h p hp,decide_false,decide_true,eq_self,h₁,h₂,and_self]
  obtain ⟨c,hc⟩ := FinCount.colour E P hr
  rw [Fintype.card_bool] at hc
  refine ⟨_,?_,hc,disjoint_left.mpr ?_⟩
  · exact fun _ hp => (on_filter.mp hp).1
  intro x hx hy
  obtain ⟨p,hp,rfl⟩ := on_image.mp hx
  obtain ⟨q,hq,he⟩ := on_image.mp hy
  have hh := (on_filter.mp hp).2.1
  have ht := (on_filter.mp hq).2.2
  rw [he] at ht
  exact Bool.false_ne_true (hh.symm.trans ht)

end Turaudit.Routing
