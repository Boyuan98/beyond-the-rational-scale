module

public import Audit.Sampling
public import Audit.Contraction

/-! Lifting a bounded-degree bipartite estimate to ordinary hosts,
by strong induction on the order. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cap
open SimpleGraph Filter Finset
open scoped Classical

variable {W : Type*} {F : SimpleGraph W} {a d : ℝ}

def BoundedAt (F : SimpleGraph W) (a d : ℝ) (n : ℕ) : Prop :=
  ∀ J : SimpleGraph (Fin n), F.Free J → J.IsBipartite →
    (∀ x, J.degree x ≤ cap n d) → (J.edgeFinset.card:ℝ) ≤ 4*(n:ℝ)^a

theorem initial (F : SimpleGraph W) (a : ℝ) (ha : 0 ≤ a) (N : ℕ) :
    ∃ C : ℝ, 16 ≤ C ∧ ∀ n : ℕ, 0 < n → n < N → ex F n ≤ C*(n:ℝ)^a := by
  let C := 16 + ∑ i ∈ range N, ex F i
  have h : 16 ≤ C := le_add_of_nonneg_right (sum_nonneg fun i _ => Nat.cast_nonneg _)
  refine ⟨C,h,?_⟩
  intro n hn hn'
  have hb : ex F n ≤ ∑ i ∈ range N, ex F i :=
    single_le_sum (f := ex F) (fun i _ => Nat.cast_nonneg _) (mem_range.mpr hn')
  have hc : 0 ≤ C := by linarith
  calc
    _ ≤ C := hb.trans (le_add_of_nonneg_left (by norm_num))
    _ ≤ _ := le_mul_of_one_le_right hc (Real.one_le_rpow (by exact_mod_cast hn) ha)

theorem uncap (hF : Shape F) (ha : 1 < a) (had : a < 1+d)
    (hB : ∀ᶠ n in atTop, BoundedAt F a d n) :
    ∃ C : ℝ, 16 ≤ C ∧ ∀ n : ℕ, 0 < n → ex F n ≤ C*(n:ℝ)^a := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hB.and (contraction ha had))
  obtain ⟨C,hc,hi⟩ := initial F a (by linarith) N
  have hc0 : 0 < C := by linarith
  refine ⟨C,hc,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hsmall : n < N
    · exact hi n hn hsmall
    obtain ⟨hbounded,hcontract⟩ := hN n (le_of_not_gt hsmall)
    have hr : 0 ≤ C*(n:ℝ)^a := by positivity
    have hiff := extremalNumber_le_iff_of_nonneg (V := Fin n) F hr
    rw [Fintype.card_fin] at hiff
    apply hiff.mpr
    intro G _ hG
    obtain ⟨B,hBG,hbip,hhalf⟩ := half_cut G
    have hhalf' : (G.edgeFinset.card : ℝ) ≤ 2*B.edgeFinset.card := by
      have he : G.edgeFinset.card ≤ 2*B.edgeFinset.card := by
        convert hhalf using 2
        ext e
        simp only [mem_edgeFinset]
      exact_mod_cast he
    have hfree : F.Free B := fun h => hG (h.trans_le hBG)
    obtain ⟨J,hJB,hd,hmax⟩ := truncate B (cap n d)
    have hj := hbounded J (fun h => hfree (h.trans_le hJB))
      (Colorable.mono_left hJB hbip) hd
    let s := (saturated J (cap n d)).card
    let e := B.edgeFinset.card - J.edgeFinset.card
    have hse := omitted hF hfree hJB hmax
    rw [Fintype.card_fin] at hse
    change (s = 0 → e = 0) ∧ s * e ≤ n * extremalNumber (2*s) F at hse
    have hs : (s:ℝ)*cap n d ≤ 8*(n:ℝ)^a := by
      have hh : (s:ℝ)*cap n d ≤ 2*J.edgeFinset.card := by
        exact_mod_cast (saturation_size J (cap n d))
      linarith
    obtain ⟨hsn,hgain⟩ := hcontract s hs
    apply absorb (e := (e:ℝ)) hc hgain
    · have hsum : (e:ℝ) + J.edgeFinset.card = B.edgeFinset.card := by
        exact_mod_cast (Nat.sub_add_cancel
          (card_le_card (edgeFinset_subset_edgeFinset.mpr hJB)))
      linarith
    · intro h0
      exact_mod_cast hse.1 h0
    · by_cases hsz : s = 0
      · rw [hsz,Nat.cast_zero,zero_mul]
        positivity
      have hh : (s:ℝ)*e ≤ (n:ℝ)*ex F (2*s) := by unfold ex; exact_mod_cast hse.2
      exact hh.trans (mul_le_mul_of_nonneg_left (ih _ hsn (by omega)) (Nat.cast_nonneg _))

theorem ordinary_upper (hF : Shape F) (ha : 1 < a) (had : a < 1+d)
    (hB : ∀ᶠ n in atTop, BoundedAt F a d n) : Upper (ex F) a := by
  obtain ⟨C,hc,hh⟩ := uncap hF ha had hB
  exact ⟨C,by linarith,(eventually_gt_atTop 0).mono hh⟩

end Turaudit.Cap
