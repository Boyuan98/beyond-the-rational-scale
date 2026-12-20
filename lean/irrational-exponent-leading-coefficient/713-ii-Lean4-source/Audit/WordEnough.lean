module

public import Audit.WordFresh

/-! The terminal nonzero tests consume no new implicit starts. Their target need only lie in V, and the same exclusion set applies to the target and its four colours. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire Filter Real
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {N b₀ : ℝ}
open Pairing
variable {E : Finset (W × W)} {V S : Finset W}

theorem Space.pick (f : Space N K) (hb : Bounds N b₀ T) (hh : pathCount N ≤ (s.M 3 0:ℝ))
    (hx : x∈starts T K N) (hs : S.card ≤ K) :
    ∃ y w, Usable T K N true x y w ∧ y ∉ S ∧ ¬ hits S w := by
  obtain ⟨hv,hl⟩ := on_filter.mp hx
  by_contra! h
  have he (y) (hy : y∈T.V \ insert x S) :
      pathCount N/2 ≤ ((discard T K N true (x,y)).card:ℝ) := by
    obtain ⟨hy,he⟩ := mem_sdiff.mp hy
    have h₁ : x≠y := fun heq => he (mem_insert.mpr (.inl heq.symm))
    have h₂ : y ∉ S := fun heq => he (mem_insert.mpr (.inr heq))
    exact f.no_fresh hb hh hv hy h₁ hs (fun w hu => h y w hu h₂)
  have hc : choices (T.V \ insert x S) (fun y => discard T K N true (x,y)) ⊆
      atStart T K N x := by
    rintro ⟨y,w⟩ hw
    obtain ⟨hy,hw⟩ := mem_choices.mp hw
    exact mem_choices.mpr ⟨(mem_sdiff.mp hy).1,hw⟩
  have hn : 0 ≤ pathCount N := by
    exact (show (0:ℝ) ≤ 8*K*(high N)^2 by positivity).trans f.colours
  exact f.gain.not_ge ((mul_le_mul_of_nonneg_right (f.ends_left hb hs x)
    (div_nonneg hn (by norm_num))).trans ((choice_ge he).trans ((Nat.cast_le.mpr (card_le_card hc)).trans hl)))

def terminal (y : W) (w : Spell W) : Wire.Check → W
  | none => y
  | some j => w j

theorem Space.enough (f : Space N K) (hb : Bounds N b₀ T) (hh : pathCount N ≤ (s.M 3 0:ℝ)) :
    Wire.enough (alphabet T K N (starts T K N)) K := by
  intro x S hs
  obtain ⟨y,w,hu,hy,hw⟩ := f.pick hb hh x.property hs
  obtain ⟨p,hp,_,h₄⟩ := word_mem.mp hu.1
  have he (j) : y≠w j := h₄ ▸ hp.avoids 4 j
  refine ⟨terminal y w,hu,?_,?_⟩
  · rintro (_|j) (_|k) h
    · rfl
    · exact False.elim (he k h)
    · exact False.elim (he j h.symm)
    · exact congrArg some (hp.rainbow h)
  · rintro (_|j)
    · exact hy
    · exact fun hj => hw ⟨j,hj⟩

end Turaudit.Transport
