module

public import Audit.IrrationalLimit

/-! The ordinary host, graph type, connectedness, limiting variable and all-order bounds without project-local notation in the statement. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Result
open SimpleGraph Filter Topology
open scoped Classical
theorem limit_explicit :
    ∃ (k m : ℕ) (F : SimpleGraph (Fin m)) (a : ℝ),
      10^40 < k ∧ k.Prime ∧ k ≡ 1 [MOD 117] ∧
      a = 2 - (k:ℝ) / (2 * (k:ℝ) - 117 - Real.sqrt 2 / (10^4 * (k:ℝ))) ∧
      Irrational a ∧ 1 < a ∧ a < 3/2 ∧ F.Connected ∧ F.IsBipartite ∧
      (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (extremalNumber n F:ℝ) ≤ C * (n:ℝ)^a) ∧
      (∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        c * (n:ℝ)^(a-δ) ≤ (extremalNumber n F:ℝ)) ∧
      Tendsto (fun n : ℕ => Real.log (extremalNumber n F:ℝ) / Real.log (n:ℝ))
        atTop (𝓝 a) := by
  obtain ⟨k,m,F,hk,hF,hi,hlo,hhi,hu,hl,_,ht,_⟩ := Result.single
  refine ⟨k,m,F,alpha k,hk.1,hk.2.1,hk.2.2,?_,hi,hlo,hhi,
    hF.1,hF.2.1,hF.2.2.1,hF.2.2.2,hu,hl,ht⟩
  norm_num [alpha,exponent,den,xi,Turaudit.C]


theorem no_rational :
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)), F.Connected ∧ F.IsBipartite ∧
      (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧ ∀ q : ℚ,
      ¬∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop,
        c * (n:ℝ)^(q:ℝ) ≤ (extremalNumber n F:ℝ) ∧
        (extremalNumber n F:ℝ) ≤ C * (n:ℝ)^(q:ℝ) := by
  obtain ⟨_,m,F,_,hF,_,_,_,_,_,_,_,hq,_⟩ := single
  refine ⟨m,F,hF.1,hF.2.1,hF.2.2.1,hF.2.2.2,?_⟩
  rintro q ⟨c,C,hc,hC,h⟩
  exact hq q ⟨⟨c,hc,h.mono (fun _ hh => hh.1)⟩,⟨C,hC,h.mono (fun _ hh => hh.2)⟩⟩

theorem family_limit : ∃ K : ℕ, ∀ k : ℕ, K<k → k.Prime → k ≡ 1 [MOD 117] →
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)), Shape F ∧ Irrational (alpha k) ∧
      Upper (ex F) (alpha k) ∧ (∀ δ : ℝ, 0<δ → Lower (ex F) (alpha k-δ)) ∧
      Tendsto (rate (ex F)) atTop (𝓝 (alpha k)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp all
  refine ⟨max N (10^40),?_⟩
  intro k hk hp hr
  obtain ⟨m,F,ho,hl,_⟩ := hN k (max_lt_iff.mp hk).1.le ⟨(max_lt_iff.mp hk).2,hp,hr⟩
  exact ⟨m,F,ho.shape,ho.irrational,ho.upper,hl,ho.log_limit⟩

end Turaudit.Result
