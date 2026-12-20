module

public import Audit.ProjectiveActual

/-! Rigidity for the very same integer system used in the common-level lower bound. Both the consistency and field-size thresholds are fixed before all named coordinates. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Projective
open Finset Matrix Vectors PlaneModel Separation
open scoped Classical
open OrbitRows Project Local
variable {k n m p b h : ℕ} [NeZero k] {R I J : Type} [Field R] {Y : Condition k}
    {x : I → Vec R} {j : J → Vec R} {τ : R ≃+* R}
    {Γ : Set (Scene Y R → Prop)} {f : Param k n → ℤ}

omit [NeZero k] in
theorem affine_nonempty [Fintype R] [Fintype I] (hx : Faithful x)
    (hn : ∀ i, Vectors.Normal (x i))
    (hr : (Fintype.card R:ℝ)^(1+beta k)≤Fintype.card I)
    (hl : ((Fintype.card R+1+2*(k*Fintype.card R)+0:ℕ):ℝ)<(Fintype.card R:ℝ)^(1+beta k)) :
    (retained x).Nonempty := by
  apply card_pos.mp
  have he : Fintype.card R+1+2*(k*Fintype.card R)+0<Fintype.card I := by
    exact_mod_cast (hl.trans_le hr)
  have hi := retained_card hx hn
  omega

theorem rigidity (hk : Admissible k) (hf : Chosen f p) :
    ∃ C b, Rigidity (Level.same (toSystem f) C) b := by
  have h₀ : 118≤k := by have := hk.1;omega
  obtain ⟨c,hc⟩ := RichLine.reads hk hf.sliced
  let C := max c p
  obtain ⟨m,hm⟩ := sample f
  obtain ⟨l,hl⟩ := comparison f m (verify k m) (limit k)
  obtain ⟨b,q,hb⟩ := hc C (le_max_left _ _) (max l (2+2*p))
  obtain ⟨Q,hQ⟩ := unique h₀ hk.2.1 n
  obtain ⟨r,hr⟩ := threshold h₀ 0
  refine ⟨C,b,max q (max Q r),?_⟩
  intro R I J _ _ _ _ x j i hsize hx hj hn _ hRich hcons
  obtain ⟨hq,hQ',hr'⟩ := (show q≤Fintype.card R ∧ Q≤Fintype.card R ∧ r≤Fintype.card R by
    simpa only [max_le_iff] using hsize)
  obtain ⟨Γ,τ,hs,hu,ht,ho,hz⟩ := hb R I J x j i hq hx hj hRich hcons
  have hp : p<ringChar R := (field hs).characteristic hu (le_max_right _ _)
    (fun w => lt_of_le_of_lt (le_max_right c p) w.ok.1)
  have hd := hQ _ τ (QE.up R) x (hf _ (by rw [Perturb.up_char];exact hp)).2
    ho hz hQ' hx hn hRich.1
  have he := (PlaneField.outer_size hk.2.1 τ ho hz).2
  have ha := (hr _ (he ▸ hr')).2
  rw [←he,zero_mul] at ha
  obtain ⟨v,hv,hi⟩ := hm _ _ _ (affine_nonempty hx hn hRich.1 ha) hd
  exact hl _ hs (hu.reduce (le_max_left _ _)) ht (actual hs ht v hv) hi

theorem goal {k : ℕ} (hk : Admissible k) : Level.Goal k := by
  let : NeZero k := ⟨hk.2.1.ne_zero⟩
  obtain ⟨n,f,p,hf⟩ := Separation.choose (k:=k) (by have := hk.1;omega)
  exact ⟨toSystem f,rigidity hk hf⟩

end Turaudit.Projective
