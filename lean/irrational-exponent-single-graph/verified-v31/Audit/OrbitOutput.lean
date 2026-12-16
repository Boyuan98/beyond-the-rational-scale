module

public import Audit.OrbitQuery

/-! Finite output is a consequence of finiteness in the algebraic closure, even when the linear combination of the conjugates has collisions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.OrbitRead
open Finset Fibre Slice OrbitRows Perturb Local
open scoped Classical
variable {k n b m c : ℕ} [NeZero k] {K : Type} [Field K]

def pack (A : Gate k n K) (p : Rows b m K) (w : Fin c → K) : Data k n b m c K :=
  Sum.elim (Sum.elim (setup A.a A.d A.t) (stack k A.σ p)) (fun i => A.σ (w i))

theorem finite_outputs [IsAlgClosed K] (v : Data k n b m c K)
    (h : ¬Bad (univ.erase (0:Fin k)) (params v) (coef v)) (a : Input c → K) :
    {z | query k n b m c K v a z}.Finite := by
  let t := fun i => {x | Box (works (params v) (coef v)) (univ.erase (0:Fin k))
    (fun _ => a i) x}
  have ht : ∀ i, (t i).Finite := fun i => not_not.mp h (fun _ => a i)
  have hp := Set.Finite.pi' (t:=t) ht
  apply (hp.image (fun x => value v (Function.uncurry x))).subset
  rintro z ⟨x,hx,rfl⟩
  refine ⟨fun i j => x (i,j),?_,rfl⟩
  intro i
  refine ⟨(hx i).1,?_⟩
  intro j hj
  have e : j=0 := by
    by_contra h0
    exact hj (mem_erase.mpr ⟨h0,mem_univ _⟩)
  rw [e]
  exact (hx i).2

theorem realized (hk : 1<k) (A : Gate k n K) (p : Rows b m K) (w : Fin c → K)
    (a : Input c → K) (hf : A.fibre p)
    (hh : ∀ i r, A.hit (Fibre.eval (p r) (a i))) :
    QE.Realized (query k n b m c) (pack A p w) a (A.σ (combine w a)) := by
  let g := QE.up K
  let v := g ∘ pack A p w
  have he : params v=setup (g ∘ A.a) (g ∘ A.d) (g ∘ A.t) := by
    funext i
    rcases i with v|v|v <;> rfl
  refine ⟨finite_outputs v (by rw [he];exact hf) _,?_⟩
  refine ⟨fun ij => g (conjugate k A.σ (a ij.1) ij.2),?_,?_⟩
  · intro i
    refine ⟨?_,by simp [conjugate,g]⟩
    intro r
    change Lands (g ∘ A.a) (g ∘ A.d) (g ∘ A.t)
      (run (g ∘ stack k A.σ p) (g ∘ conjugate k A.σ (a i)) r)
    rw [run_conjugate]
    exact (hh i r).map g
  have ho : (1:Fin k).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt hk]
  simp only [value,combine,factors,Function.comp_apply,pack,Sum.elim_inr,
    conjugate,g,ho,pow_one,map_sum,map_mul,map_sub]

end Turaudit.OrbitRead
