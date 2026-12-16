module

public import Audit.ProjectiveCompare
public import Audit.ProjectivePower

/-! Uniqueness of the first factor over the algebraic closure, using only a common-level equation on non-poles. This implication makes no assumption of irreducibility. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Vectors PlaneModel Separation
open scoped Classical
open Level OrbitRows
variable {k n d : ℕ} {R K : Type} [Field R] [Field K] {τ : R ≃+* R}
    {g : R →+* K} {P : Finset (R × R)} {A : Maps k K}
variable [NeZero k] {a : Param k n → K} {t : Fin 117 → K}

def Determined (a : Param k n → K) (τ : R ≃+* R) (g : R →+* K) (P : Finset (R × R)) :=
  ∀ (A B : Maps k K) (t u : Fin 117 → K),
    Works a τ g A t P → Works a τ g B u P → Equivalent (A 0) (B 0)

theorem unique (hk : 118≤k) (hp : k.Prime) (n : ℕ) :
    ∃ Q : ℕ, ∀ {K R I : Type} [Field K] [IsAlgClosed K] [Field R] [Fintype R] [Fintype I]
      (a : Param k n → K) (τ : R ≃+* R) (g : R →+* K) (x : I → Vec R),
      Separates (2*k-117) a → τ^k=1 → (∃ z, τ z≠z) → Q≤Fintype.card R →
      Faithful x → (∀ i, Vectors.Normal (x i)) →
      (Fintype.card R:ℝ)^(1+beta k)≤Fintype.card I →
      Determined a τ g (retained x) := by
  obtain ⟨B,hB⟩ := estimate k n (2*k-117) (by omega)
  obtain ⟨Q,hQ⟩ := threshold hk B
  refine ⟨Q,?_⟩
  intro K R I _ _ _ _ _ a τ g x hs ho hz hq hx hn hr A A' t t' ha hb
  by_contra he
  let U := fun e : Bool => if e then A' else A
  let T := fun e : Bool => if e then t' else t
  have hu : ∀ e, Works a τ g (U e) (T e) (retained x) := by
    rintro (_|_)
    · exact ha
    exact hb
  obtain ⟨S,hc,ht⟩ := both hu
  obtain ⟨v,E,w,hv,hE,hw,hw'⟩ := FieldGrid.cover hp ho hz g
  obtain ⟨hm,hsmall⟩ := hQ E.card (hE ▸ hq)
  have hvalid : Valid (code v U T) := valid hv (fun e => (hu e).1) he
  have hgrid : ∀ z∈S.image w, ∀ i, z i∈E := by
    intro z h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact hw p
  have hfit : ∀ z∈S.image w, ∀ e, Accept a (code v U T) z e := by
    intro z h e
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rw [Accept,compute,hw']
    exact ht p hp e
  have hb' := hB K a _ E (S.image w) hs hvalid hm hgrid hfit
  rw [card_image_of_injective _ (encoding_injective hw'),Nat.sub_sub,show 117+1=(118:ℕ) from rfl] at hb'
  have hi := retained_card hx hn
  rw [←hE] at hsmall
  have hl : Fintype.card I ≤ Fintype.card R+1+2*(k*Fintype.card R)+B*E.card^(2*k-118) := by
    omega
  exact hsmall.not_ge (hr.trans (by exact_mod_cast hl))

end Turaudit.Projective
