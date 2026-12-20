module

public import Audit.FieldGridBasis

/-! Two copies of the Vandermonde map carry a coordinate grid to the conjugate pairs. The same linear map is invertible over the full algebraic closure. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.FieldGrid
open Finset Matrix PlaneField Level Separation
open scoped Classical
variable {k n : ℕ} {R K : Type} [Field R] [Field K] {τ : R ≃+* R}

def lift (v : Fin k → K) (w : Input k K) (e : Bool) : Fin k → K :=
  (vandermonde v).mulVec (fun j => w (j,e))

def picture (v : Fin k → K) (w : Input k K) : Level.Blocks k K :=
  fun j => (lift v w false j,lift v w true j)

theorem bijective {v : Fin k → K} (hv : Function.Injective v) :
    Function.Bijective (picture v) := by
  have hu := unit hv
  constructor
  · intro w z he
    have ht (e : Bool) : lift v w e=lift v z e := by
      funext j
      cases e
      · exact congrArg Prod.fst (congrFun he j)
      exact congrArg Prod.snd (congrFun he j)
    funext l
    exact congrFun (mulVec_injective_of_isUnit hu (ht l.2)) l.1
  intro x
  have hs := mulVec_surjective_iff_isUnit.mpr hu
  obtain ⟨w,hw⟩ := hs (fun j => (x j).1)
  obtain ⟨z,hz⟩ := hs (fun j => (x j).2)
  exact ⟨fun l => if l.2 then z l.1 else w l.1,
    funext fun j => Prod.ext (congrFun hw j) (congrFun hz j)⟩

theorem lift_eval (g : R →+* K) (z : R) (c : Fin k → fix τ) (j : Fin k) :
    (vandermonde (g ∘ Perturb.conjugate k τ z)).mulVec (fun l => g (c l:R)) j=
      g ((τ^j.val) (expansion τ z c)) := by
  rw [←expansion_spec]
  simp only [mulVec,dotProduct,vandermonde_apply,map_sum,map_mul,map_pow,Function.comp_apply]

theorem cover [Fintype R] (hk : k.Prime) (ho : τ^k=1) (hz : ∃ z, τ z≠z) (g : R →+* K) :
    ∃ (v : Fin k → K) (E : Finset K) (w : R × R → Input k K),
      Function.Injective v ∧ Fintype.card R=E.card^k ∧
      (∀ p i, w p i∈E) ∧ ∀ p, picture v (w p)=OrbitRows.via g (twist τ p) := by
  let : Fintype (fix τ) := Fintype.ofFinite _
  obtain ⟨z,hz⟩ := hz
  choose c hc using (basis hk ho hz).2
  let v := g ∘ Perturb.conjugate k τ z
  let f : fix τ → K := fun x => g x.val
  let w := fun (p : R × R) (i : Coord k) => f (c (if i.2 then p.2 else p.1) i.1)
  refine ⟨v,univ.image f,w,g.injective.comp (Perturb.distinct hk ho hz),?_,?_,?_⟩
  · have hf : Function.Injective f := g.injective.comp Subtype.val_injective
    rw [card_image_of_injective _ hf,card_univ]
    simpa only [Nat.card_eq_fintype_card] using (outer_size hk τ ho ⟨_,hz⟩).2
  · exact fun _ _ => mem_image_of_mem f (mem_univ _)
  intro p
  funext j
  exact Prod.ext ((lift_eval g z (c p.1) j).trans (by rw [hc];rfl))
    ((lift_eval g z (c p.2) j).trans (by rw [hc];rfl))

end Turaudit.FieldGrid
