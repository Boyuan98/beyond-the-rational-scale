module

public import Audit.VectorDual

/-! A faithful projective list is encoded by actual nonzero homogeneous vectors. Changing their representatives has no effect on the incidence predicate. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Vectors
open Finset PG Module Matrix
open scoped Classical
variable {K : Type} [Field K] {a b c d : Vec K}
variable {V P L : Type} [AddCommGroup V] [Module K V]

def Faithful {I : Type} (f : I → Vec K) :=
  (∀ i, f i≠0) ∧ ∀ i j, Rel (f i) (f j) → i=j

theorem Faithful.smul {I : Type} {f : I → Vec K} (h : Faithful f) (i j : I)
    (s : K) (he : f i=s • f j) : i=j := by
  have hs : s≠0 := fun ez => h.1 i (by rw [he,ez,zero_smul])
  exact h.2 i j ⟨s,hs,he⟩

def reps {p : P → Vec K} {l : L → Vec K} (hp : Faithful p) (hl : Faithful l) :
    PG.Reps K (Vec K) P L where
  pt := p
  ln := toForm K ∘ l
  pt0 := hp.1
  ln0 := fun i => (map_ne_zero_iff _ (toForm K).injective).mpr (hl.1 i)
  pt_inj := hp.smul
  ln_inj := fun i j s he => hl.smul i j s ((toForm K).injective (by rw [map_smul]; exact he))

theorem on_reps {p : P → Vec K} {l : L → Vec K} (hp : Faithful p) (hl : Faithful l)
    (x : P) (j : L) : PG.onLine (reps hp hl) x j ↔ l j ⬝ᵥ p x = 0 := Iff.rfl

theorem carry {f : P → V} (U : V ≃ₗ[K] Vec K)
    (h₁ : ∀ x, f x≠0) (h₂ : ∀ x y (s : K), f x=s • f y → x=y) :
    Faithful (U ∘ f) := by
  constructor
  · exact fun x => (map_ne_zero_iff _ U.injective).mpr (h₁ x)
  rintro x y ⟨s,_,e⟩
  exact h₂ x y s (U.injective (by rw [map_smul]; exact e))

theorem points (r : Reps K V P L) (U : V ≃ₗ[K] Vec K) : Faithful (U ∘ r.pt) :=
  carry U r.pt0 r.pt_inj

theorem lines (r : Reps K V P L) (U : V ≃ₗ[K] Vec K) : Faithful (covector U ∘ r.ln) :=
  carry (covector U) r.ln0 r.ln_inj

theorem Faithful.different {I : Type} {f : I → Vec K} (h : Faithful f)
    {i j : I} (hne : i≠j) {x y : Vec K} (hx : Rel x (f i)) (hy : Rel y (f j)) :
    x ⨯₃ y≠0 :=
  cross_ne (hx.to_ne (h.1 i)) (hy.to_ne (h.1 j))
    (fun he => hne (h.2 i j ((hx.symm.trans he).trans hy)))

theorem Faithful.merge {I : Type} {f : I → Vec K} (h : Faithful f)
    {i j : I} (hne : i≠j) {x y z : Vec K} (hx : Rel x (f i)) (hy : Rel y (f j))
    (hz : z≠0) (ha : f i ⬝ᵥ z=0) (hb : f j ⬝ᵥ z=0) : Rel (x ⨯₃ y) z :=
  Vectors.join (h.different hne hx hy) hz ((hx.dot (.refl _)).mpr ha)
    ((hy.dot (.refl _)).mpr hb)

end Turaudit.Vectors
