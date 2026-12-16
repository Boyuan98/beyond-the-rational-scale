module

public import Audit.OrbitSeparate

/-! Each orbit may have a nontrivial stabilizer. In characteristic zero the multiplicity at a distinguished orbit point is always nonzero. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.OrbitRows
open Finset Level Freedom
open scoped Classical
variable {I H G K : Type} {n : ℕ} [Field K] [Fintype H] [Fintype G]

theorem independent [CharZero K] (x : H → G → I → K) (t : G)
    (hn : Fintype.card H * Fintype.card G≤n)
    (hd : ∀ i j u, x i u=x j t → i=j) :
    LinearIndependent K (fun i => row (n:=n) (x i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hm : Moments (Function.uncurry x) (fun w => c w.1) n := by
    intro w
    have hv := congrFun hc w
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_apply] at hv
    simp only [Pi.smul_apply,smul_eq_mul,row,mul_sum,Pi.zero_apply] at hv
    exact hv
  have hh := isolate hm (x j t) univ (fun _ _ _ => mem_univ _)
    (by rw [card_univ,Fintype.card_prod];exact hn)
  rw [Fintype.sum_prod_type,sum_eq_single j] at hh
  · let s := univ.filter fun u => x j u=x j t
    have hq : 0<s.card := card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    change (∑ u, if x j u=x j t then c j else 0)=0 at hh
    rw [←sum_filter,sum_const,nsmul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hq.ne')
  · intro i _ hi
    exact sum_eq_zero fun u _ => ite_eq_right fun he => hi (hd _ _ _ he)
  simp

end Turaudit.OrbitRows
