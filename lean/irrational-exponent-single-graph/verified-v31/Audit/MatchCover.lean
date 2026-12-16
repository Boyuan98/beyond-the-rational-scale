module

public import Audit.MatchApply

/-! A maximal set of disjoint comparable matchings covers the given domain up to the threshold of the matching lemma. All statements use the original comparison relation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
open Selector Filter Real Boards
variable {V : Type*} {E F Y : Finset (V × V)} {N θ : ℝ} {K : ℕ}
    {C : Comp V} {i : Bool} {D : Finset (Finset (V × V))}

def covered (D : Finset (Finset (V × V))) := D.biUnion id

theorem covered_mem {p : V × V} : p ∈ covered D ↔ ∃ Y ∈ D, p∈Y := mem_biUnion

structure Pack (C : Comp V) (i : Bool) (N θ : ℝ)
    (E : Finset (V × V)) (D : Finset (Finset (V × V))) : Prop where
  sub : ∀ Y∈D, Y ⊆ E
  size : ∀ Y∈D, matchSize N θ ≤ (Y.card:ℝ)
  matching : ∀ Y∈D, Independent Y
  compare : ∀ Y∈D, Compatible C i Y
  apart : ∀ Y∈D, ∀ F∈D, Y≠F → Disjoint Y F

theorem Pack.subset (h : Pack C i N θ E D) : covered D ⊆ E := by
  intro p hp
  obtain ⟨Y,hy,he⟩ := covered_mem.mp hp
  exact h.sub Y hy he

theorem Pack.count (h : Pack C i N θ E D) :
    (D.card:ℝ)*matchSize N θ ≤ (E.card:ℝ) := by
  have he : (D : Set (Finset (V × V))).PairwiseDisjoint id :=
    fun _ hx _ hy => h.apart _ hx _ hy
  have hh := card_le_card h.subset
  unfold covered at hh
  rw [card_biUnion he] at hh
  have ha := choice_ge (F:=id) (R:=D) h.size
  rw [card_choices] at ha
  exact ha.trans (Nat.cast_le.mpr hh)

theorem Pack.grow (h : Pack C i N θ E D) (hs : Y ⊆ E \ covered D)
    (hn : matchSize N θ ≤ (Y.card:ℝ)) (hm : Independent Y) (hc : Compatible C i Y) :
    Pack C i N θ E (insert Y D) := by
  have hh (F) (hf : F∈D) : Disjoint Y F :=
    disjoint_left.mpr fun _ he hd => (mem_sdiff.mp (hs he)).2 (covered_mem.mpr ⟨F,hf,hd⟩)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro Z hz
    rcases mem_insert.mp hz with rfl|ht
    · exact hs.trans sdiff_subset
    · exact h.sub _ ht
  · intro Z hz
    rcases mem_insert.mp hz with rfl|ht
    · exact hn
    · exact h.size _ ht
  · intro Z hz
    rcases mem_insert.mp hz with rfl|ht
    · exact hm
    · exact h.matching _ ht
  · intro Z hz
    rcases mem_insert.mp hz with rfl|ht
    · exact hc
    · exact h.compare _ ht
  intro A ha B hb hne
  rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with he|hb
  · exact (hne he.symm).elim
  · exact hh _ hb
  · subst B
    exact (hh _ ha).symm
  · exact h.apart A ha B hb hne

theorem Supply.pack (h : Supply C i N θ) (hp : 0<matchSize N θ) (ho : off E) :
    ∃ D, Pack C i N θ E D ∧ ((E \ covered D).card:ℝ) < needSize N θ := by
  let A := E.powerset.powerset.filter (Pack C i N θ E)
  have ha : A.Nonempty := ⟨∅,on_filter.mpr ⟨by simp,by constructor <;> simp⟩⟩
  obtain ⟨D,hd,hm⟩ := exists_max_image A card ha
  have hh := (on_filter.mp hd).2
  refine ⟨D,hh,?_⟩
  by_contra! he
  obtain ⟨Y,hy,hn,h₁,h₂⟩ := h _ (fun p hx => ho p (mem_sdiff.mp hx).1) he
  have hq : Y ∉ D := by
    intro hu
    have hp' : 0<Y.card := by exact_mod_cast hp.trans_le hn
    obtain ⟨x,hx⟩ := card_pos.mp hp'
    exact (mem_sdiff.mp (hy hx)).2 (covered_mem.mpr ⟨Y,hu,hx⟩)
  have ht := hh.grow hy hn h₁ h₂
  have hg := hm (insert Y D) (on_filter.mpr
    ⟨mem_powerset.mpr fun _ hx => mem_powerset.mpr (ht.sub _ hx),ht⟩)
  rw [card_insert_of_notMem hq] at hg
  omega

end Turaudit.Matching
