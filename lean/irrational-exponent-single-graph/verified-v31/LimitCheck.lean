import Audit.IrrationalExplicit
open Filter Topology SimpleGraph
open Turaudit
#print Turaudit.ex
#print Turaudit.alpha
#print Turaudit.xi
#print Turaudit.exponent
#print Turaudit.den
#print Turaudit.C
#print Turaudit.Lower
#print Turaudit.Upper
#print Turaudit.Shape
#print Turaudit.Admissible
#print Turaudit.PaperGoal
#print Turaudit.Aux.OrdinaryPNT
#print Turaudit.Result.single
#check @Turaudit.Result.irrational_limit
#print axioms Turaudit.Result.irrational_limit
#print axioms Turaudit.Result.single
#print axioms Turaudit.Result.weak
#print axioms Turaudit.Result.sharp_of_ordinary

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

#print axioms limit_explicit
#print axioms Turaudit.Result.limit_explicit
#print axioms Turaudit.Result.no_rational
#print axioms Turaudit.Result.family_limit
#print axioms Turaudit.Projective.rigidity
#print axioms Turaudit.Result.all

