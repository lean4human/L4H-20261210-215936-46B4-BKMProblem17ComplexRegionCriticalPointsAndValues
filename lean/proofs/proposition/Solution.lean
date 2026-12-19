import Target

private noncomputable def ratH46B4 (a4 a3 a2 a0 : ℝ) (x : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let w := x.1
  let z := x.2.1
  let p1 := x.2.2.1
  let p2 := x.2.2.2
  (2 * p1 * p2 + w * p2 ^ 2) / 2 +
    (-w ^ 3 + 2 * w * z + a4 * (w ^ 2 - z) - a3 * w + a2 - a0 / z)

private noncomputable def ratF46B4 (a4 a3 a1 a0 : ℝ) (x : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let w := x.1
  let z := x.2.1
  let p1 := x.2.2.1
  let p2 := x.2.2.2
  (-(p1 ^ 2) - 2 * w * p1 * p2 + (z - w ^ 2) * p2 ^ 2) / 2 +
    (-(z ^ 2) + w ^ 2 * z - a4 * w * z + a3 * z - a1 + a0 * w / z)

private lemma poly_eq_quintic46B4 (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5) :
    c = Polynomial.X ^ 5 + Polynomial.C (c.coeff 4) * Polynomial.X ^ 4 +
      Polynomial.C (c.coeff 3) * Polynomial.X ^ 3 + Polynomial.C (c.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (c.coeff 1) * Polynomial.X + Polynomial.C (c.coeff 0) := by
  ext n
  have h5 : c.coeff 5 = 1 := by
    rw [← hd]
    exact hm.leadingCoeff
  have hgt : ∀ m, 5 < m → c.coeff m = 0 := fun m h =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  match n with
  | 0 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  | 1 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  | 2 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  | 3 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  | 4 => simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  | 5 => simp [h5, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  | m + 6 =>
    rw [hgt (m + 6) (by omega)]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]

private lemma zeroCovectorLevels_eq_rat46B4 (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5)
    (w z : ℝ) (hreg : w ^ 2 - 4 * z < 0) :
    let q : ℂ := ⟨-w / 2, Real.sqrt (4 * z - w ^ 2) / 2⟩
    let value : ℂ := c.eval₂ (algebraMap ℝ ℂ) q / q
    let g1 : ℝ := value.im / q.im
    (g1, q.re * g1 - value.re) =
      (-w ^ 3 + 2 * w * z + c.coeff 4 * (w ^ 2 - z) - c.coeff 3 * w + c.coeff 2 - c.coeff 0 / z,
       -(z ^ 2) + w ^ 2 * z - c.coeff 4 * w * z + c.coeff 3 * z - c.coeff 1 + c.coeff 0 * w / z) := by
  intro q value g1
  have hdisc : 0 < 4 * z - w ^ 2 := by linarith
  have hz_pos : 0 < z := by nlinarith
  have hz_ne : z ≠ 0 := ne_of_gt hz_pos
  have hs_pos : 0 < Real.sqrt (4 * z - w ^ 2) := Real.sqrt_pos.mpr hdisc
  have hqim_ne : q.im ≠ 0 := by
    change Real.sqrt (4 * z - w ^ 2) / 2 ≠ 0
    positivity
  have hsq : Real.sqrt (4 * z - w ^ 2) ^ 2 = 4 * z - w ^ 2 := Real.sq_sqrt (le_of_lt hdisc)
  have hq_ne : q ≠ 0 := by
    intro h0
    apply hqim_ne
    rw [h0]
    rfl
  set a4 := c.coeff 4
  set a3 := c.coeff 3
  set a2 := c.coeff 2
  set a1 := c.coeff 1
  set a0 := c.coeff 0
  set H1 : ℝ := -w ^ 3 + 2 * w * z + a4 * (w ^ 2 - z) - a3 * w + a2 - a0 / z
  set F1 : ℝ := -(z ^ 2) + w ^ 2 * z - a4 * w * z + a3 * z - a1 + a0 * w / z
  have hq_quad : q ^ 2 + (w : ℂ) * q + (z : ℂ) = 0 := by
    apply Complex.ext
    · rw [sq]
      simp only [q, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re]
      nlinarith [hsq]
    · rw [sq]
      simp only [q, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im]
      ring
  have hc_eval : c.eval₂ (algebraMap ℝ ℂ) q =
      q ^ 5 + (a4 : ℂ) * q ^ 4 + (a3 : ℂ) * q ^ 3 + (a2 : ℂ) * q ^ 2 + (a1 : ℂ) * q + (a0 : ℂ) := by
    conv_lhs => rw [poly_eq_quintic46B4 c hm hd]
    simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
      Polynomial.eval₂_X, a4, a3, a2, a1, a0]
  have hcq_eq : c.eval₂ (algebraMap ℝ ℂ) q = q * ((H1 : ℂ) * q - (F1 : ℂ)) := by
    have hpoly : q ^ 5 + (a4 : ℂ) * q ^ 4 + (a3 : ℂ) * q ^ 3 + (a2 : ℂ) * q ^ 2 +
        (a1 : ℂ) * q + (a0 : ℂ) - q * ((H1 : ℂ) * q - (F1 : ℂ)) =
        (q ^ 2 + (w : ℂ) * q + (z : ℂ)) *
          (q ^ 3 + ((a4 - w : ℝ) : ℂ) * q ^ 2 + ((a3 - a4 * w + w ^ 2 - z : ℝ) : ℂ) * q +
            ((a0 / z : ℝ) : ℂ)) := by
      have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_ne
      simp only [H1, F1, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_ofNat]
      field_simp [hzC]
      ring
    rw [hc_eval]
    have h0 := hpoly
    rw [hq_quad, zero_mul] at h0
    exact sub_eq_zero.mp h0
  have hval : value = (H1 : ℂ) * q - (F1 : ℂ) := by
    change c.eval₂ (algebraMap ℝ ℂ) q / q = _
    rw [hcq_eq, mul_div_cancel_left₀ _ hq_ne]
  have hval_im : value.im = H1 * q.im := by
    rw [hval]
    simp [Complex.sub_im, Complex.mul_im]
  have hval_re : value.re = H1 * q.re - F1 := by
    rw [hval]
    simp [Complex.sub_re, Complex.mul_re]
  have hg1 : g1 = H1 := by
    change value.im / q.im = H1
    rw [hval_im, mul_div_cancel_right₀ _ hqim_ne]
  ext
  · exact hg1
  · change q.re * g1 - value.re = F1
    rw [hg1, hval_re]
    ring

private noncomputable def lin4 (d0 d1 d2 d3 : ℝ) : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  d0 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ) +
  d1 • ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) +
  d2 • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) +
  d3 • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))

private lemma lin4_apply (d0 d1 d2 d3 : ℝ) (v : ℝ × ℝ × ℝ × ℝ) :
    lin4 d0 d1 d2 d3 v = d0 * v.1 + d1 * v.2.1 + d2 * v.2.2.1 + d3 * v.2.2.2 := by
  simp [lin4]

private lemma hasFDerivAt_div_const46B4 {f g : (ℝ × ℝ × ℝ × ℝ) → ℝ}
    {f' g' : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ} {x : ℝ × ℝ × ℝ × ℝ}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y)
      ((g x)⁻¹ • f' + f x • (-((g x ^ 2)⁻¹ • g'))) x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) (-((g x ^ 2)⁻¹ • g')) x := by
    have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(g x ^ 2)⁻¹) (g x) := hasDerivAt_inv hg0
    simpa [Function.comp_def] using h1.comp_hasFDerivAt x hg
  have hmul := hf.mul hinv
  have heq : (fun y => f y / g y) = (fun y => f y * (g y)⁻¹) := by
    funext y; exact div_eq_mul_inv (f y) (g y)
  rw [heq]
  convert hmul using 1
  apply ContinuousLinearMap.ext
  intro v
  simp
  ring

private lemma hasFDerivAt_ratH46B4 (a4 a3 a2 a0 : ℝ) (x : ℝ × ℝ × ℝ × ℝ) (hz : x.2.1 ≠ 0) :
    HasFDerivAt (ratH46B4 a4 a3 a2 a0)
      (lin4
        (x.2.2.2 ^ 2 / 2 - 3 * x.1 ^ 2 + 2 * x.2.1 + 2 * a4 * x.1 - a3)
        (2 * x.1 - a4 + a0 / x.2.1 ^ 2)
        (x.2.2.2)
        (x.2.2.1 + x.1 * x.2.2.2)) x := by
  have h0 : HasFDerivAt (fun y : ℝ × ℝ × ℝ × ℝ => y.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) x := hasFDerivAt_fst
  have h1 : HasFDerivAt (fun y : ℝ × ℝ × ℝ × ℝ => y.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) x :=
    hasFDerivAt_fst.comp x hasFDerivAt_snd
  have h2 : HasFDerivAt (fun y : ℝ × ℝ × ℝ × ℝ => y.2.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) x :=
    hasFDerivAt_fst.comp x (hasFDerivAt_snd.comp x hasFDerivAt_snd)
  have h3 : HasFDerivAt (fun y : ℝ × ℝ × ℝ × ℝ => y.2.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) x :=
    hasFDerivAt_snd.comp x (hasFDerivAt_snd.comp x hasFDerivAt_snd)
  have hkin := hasFDerivAt_div_const46B4
    ((((hasFDerivAt_const (2 : ℝ) x).mul h2).mul h3).add (h0.mul (h3.pow 2)))
    (hasFDerivAt_const (2 : ℝ) x) (by norm_num)
  have hpot := ((((((h0.pow 3).neg.add (((hasFDerivAt_const (2 : ℝ) x).mul h0).mul h1)).add
      ((hasFDerivAt_const a4 x).mul ((h0.pow 2).sub h1))).sub
      ((hasFDerivAt_const a3 x).mul h0)).add (hasFDerivAt_const a2 x)).sub
      (hasFDerivAt_div_const46B4 (hasFDerivAt_const a0 x) h1 hz))
  have hH : HasFDerivAt (ratH46B4 a4 a3 a2 a0) _ x := hkin.add hpot
  convert hH using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [lin4_apply]
  field_simp [hz]
  ring

private lemma hasFDerivAt_ratF46B4 (a4 a3 a1 a0 : ℝ) (x : ℝ × ℝ × ℝ × ℝ) (hz : x.2.1 ≠ 0) :
    HasFDerivAt (ratF46B4 a4 a3 a1 a0)
      (lin4
        (-x.2.2.1 * x.2.2.2 - x.1 * x.2.2.2 ^ 2 + 2 * x.1 * x.2.1 - a4 * x.2.1 + a0 / x.2.1)
        (x.2.2.2 ^ 2 / 2 - 2 * x.2.1 + x.1 ^ 2 - a4 * x.1 + a3 - a0 * x.1 / x.2.1 ^ 2)
        (-x.2.2.1 - x.1 * x.2.2.2)
        (-x.1 * x.2.2.1 + (x.2.1 - x.1 ^ 2) * x.2.2.2)) x := by
  have h0 : HasFDerivAt (fun y : ℝ × ℝ × ℝ × ℝ => y.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) x := hasFDerivAt_fst
  have h1 : HasFDerivAt (fun y : ℝ × ℝ × ℝ × ℝ => y.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) x :=
    hasFDerivAt_fst.comp x hasFDerivAt_snd
  have h2 : HasFDerivAt (fun y : ℝ × ℝ × ℝ × ℝ => y.2.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) x :=
    hasFDerivAt_fst.comp x (hasFDerivAt_snd.comp x hasFDerivAt_snd)
  have h3 : HasFDerivAt (fun y : ℝ × ℝ × ℝ × ℝ => y.2.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) x :=
    hasFDerivAt_snd.comp x (hasFDerivAt_snd.comp x hasFDerivAt_snd)
  have hkin := hasFDerivAt_div_const46B4
    ((((h2.pow 2).neg.sub ((((hasFDerivAt_const (2 : ℝ) x).mul h0).mul h2).mul h3)).add
      ((h1.sub (h0.pow 2)).mul (h3.pow 2))))
    (hasFDerivAt_const (2 : ℝ) x) (by norm_num)
  have hpot := ((((((h1.pow 2).neg.add ((h0.pow 2).mul h1)).sub
      (((hasFDerivAt_const a4 x).mul h0).mul h1)).add
      ((hasFDerivAt_const a3 x).mul h1)).sub (hasFDerivAt_const a1 x)).add
      (hasFDerivAt_div_const46B4 ((hasFDerivAt_const a0 x).mul h0) h1 hz))
  have hF : HasFDerivAt (ratF46B4 a4 a3 a1 a0) _ x := hkin.add hpot
  convert hF using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [lin4_apply]
  field_simp [hz]
  ring

private lemma prod_surj_of_det_ne_zero {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    ∀ y : ℝ × ℝ, ∃ u v : ℝ, a * u + b * v = y.1 ∧ c * u + d * v = y.2 := by
  intro y
  refine ⟨(d * y.1 - b * y.2) / (a * d - b * c), (-c * y.1 + a * y.2) / (a * d - b * c), ?_, ?_⟩
  · have h : a * ((d * y.1 - b * y.2) / (a * d - b * c)) + b * ((-c * y.1 + a * y.2) / (a * d - b * c)) = ((a * d - b * c) * y.1) / (a * d - b * c) := by ring
    rw [h, mul_div_cancel_left₀ _ hdet]
  · have h : c * ((d * y.1 - b * y.2) / (a * d - b * c)) + d * ((-c * y.1 + a * y.2) / (a * d - b * c)) = ((a * d - b * c) * y.2) / (a * d - b * c) := by ring
    rw [h, mul_div_cancel_left₀ _ hdet]

theorem wishpool_solution : wishpool_target_prop := by
  intro c ⟨hm, hd, ha0_pos, _⟩
  dsimp only
  set a4 := c.coeff 4
  set a3 := c.coeff 3
  set a2 := c.coeff 2
  set a1 := c.coeff 1
  set a0 := c.coeff 0
  have hpart1 : ∀ (x : ℝ × ℝ × ℝ × ℝ) (value : ℝ × ℝ),
      ((x.1 ^ 2 - 4 * x.2.1 < 0 ∧
        ¬ Function.Surjective (fun dx : ℝ × ℝ × ℝ × ℝ =>
          (fderiv ℝ (fun y : ℝ × ℝ × ℝ × ℝ =>
            ((2 * y.2.2.1 * y.2.2.2 + y.1 * y.2.2.2 ^ 2) / 2 +
              (c.eval₂ (algebraMap ℝ ℂ) ⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ /
                (⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ : ℂ)).im /
                (⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ : ℂ).im,
             (-(y.2.2.1 ^ 2) - 2 * y.1 * y.2.2.1 * y.2.2.2 + (y.2.1 - y.1 ^ 2) * y.2.2.2 ^ 2) / 2 +
              ((⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ : ℂ).re *
                ((c.eval₂ (algebraMap ℝ ℂ) ⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ /
                  (⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ : ℂ)).im /
                  (⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ : ℂ).im) -
                (c.eval₂ (algebraMap ℝ ℂ) ⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ /
                  (⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ : ℂ)).re))) x) dx)) ∧
        ((2 * x.2.2.1 * x.2.2.2 + x.1 * x.2.2.2 ^ 2) / 2 +
          (c.eval₂ (algebraMap ℝ ℂ) ⟨-x.1 / 2, Real.sqrt (4 * x.2.1 - x.1 ^ 2) / 2⟩ /
            (⟨-x.1 / 2, Real.sqrt (4 * x.2.1 - x.1 ^ 2) / 2⟩ : ℂ)).im /
            (⟨-x.1 / 2, Real.sqrt (4 * x.2.1 - x.1 ^ 2) / 2⟩ : ℂ).im,
         (-(x.2.2.1 ^ 2) - 2 * x.1 * x.2.2.1 * x.2.2.2 + (x.2.1 - x.1 ^ 2) * x.2.2.2 ^ 2) / 2 +
          ((⟨-x.1 / 2, Real.sqrt (4 * x.2.1 - x.1 ^ 2) / 2⟩ : ℂ).re *
            ((c.eval₂ (algebraMap ℝ ℂ) ⟨-x.1 / 2, Real.sqrt (4 * x.2.1 - x.1 ^ 2) / 2⟩ /
              (⟨-x.1 / 2, Real.sqrt (4 * x.2.1 - x.1 ^ 2) / 2⟩ : ℂ)).im /
              (⟨-x.1 / 2, Real.sqrt (4 * x.2.1 - x.1 ^ 2) / 2⟩ : ℂ).im) -
            (c.eval₂ (algebraMap ℝ ℂ) ⟨-x.1 / 2, Real.sqrt (4 * x.2.1 - x.1 ^ 2) / 2⟩ /
              (⟨-x.1 / 2, Real.sqrt (4 * x.2.1 - x.1 ^ 2) / 2⟩ : ℂ)).re)) = value) ↔
      ∃ w : ℝ,
        (w ^ 2 - 4 * ((a3 + 3 * w ^ 2 - 2 * a4 * w) / 2) < 0 ∧
          -(2 * w - a4) * ((a3 + 3 * w ^ 2 - 2 * a4 * w) / 2) ^ 2 = a0) ∧
        x = (w, (a3 + 3 * w ^ 2 - 2 * a4 * w) / 2, 0, 0) ∧
        value = (a2 - 2 * w * ((a3 + 3 * w ^ 2 - 2 * a4 * w) / 2) +
            (2 * w - a4) * (w ^ 2 + 2 * ((a3 + 3 * w ^ 2 - 2 * a4 * w) / 2)),
          ((a3 + 3 * w ^ 2 - 2 * a4 * w) / 2) ^ 2 -
            2 * (2 * w - a4) * w * ((a3 + 3 * w ^ 2 - 2 * a4 * w) / 2) - a1) := by
    intro x value
    set mom := fun y : ℝ × ℝ × ℝ × ℝ =>
      ((2 * y.2.2.1 * y.2.2.2 + y.1 * y.2.2.2 ^ 2) / 2 +
        (c.eval₂ (algebraMap ℝ ℂ) ⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ /
          (⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ : ℂ)).im /
          (⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ : ℂ).im,
       (-(y.2.2.1 ^ 2) - 2 * y.1 * y.2.2.1 * y.2.2.2 + (y.2.1 - y.1 ^ 2) * y.2.2.2 ^ 2) / 2 +
        ((⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ : ℂ).re *
          ((c.eval₂ (algebraMap ℝ ℂ) ⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ /
            (⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ : ℂ)).im /
            (⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ : ℂ).im) -
          (c.eval₂ (algebraMap ℝ ℂ) ⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ /
            (⟨-y.1 / 2, Real.sqrt (4 * y.2.1 - y.1 ^ 2) / 2⟩ : ℂ)).re))
    have hmom_eq : ∀ y : ℝ × ℝ × ℝ × ℝ, y.1 ^ 2 - 4 * y.2.1 < 0 →
        mom y = (ratH46B4 a4 a3 a2 a0 y, ratF46B4 a4 a3 a1 a0 y) := by
      intro y hy
      have hzc := zeroCovectorLevels_eq_rat46B4 c hm hd y.1 y.2.1 hy
      have h1 := congrArg Prod.fst hzc
      have h2 := congrArg Prod.snd hzc
      dsimp only at h1 h2
      ext
      · change (2 * y.2.2.1 * y.2.2.2 + y.1 * y.2.2.2 ^ 2) / 2 + _ = ratH46B4 a4 a3 a2 a0 y
        rw [h1]; rfl
      · change (-(y.2.2.1 ^ 2) - 2 * y.1 * y.2.2.1 * y.2.2.2 + (y.2.1 - y.1 ^ 2) * y.2.2.2 ^ 2) / 2 + _ =
          ratF46B4 a4 a3 a1 a0 y
        rw [h2]; rfl
    have hopen : IsOpen {y : ℝ × ℝ × ℝ × ℝ | y.1 ^ 2 - 4 * y.2.1 < 0} := by
      refine isOpen_lt ?_ continuous_const
      exact (continuous_fst.pow 2).sub (continuous_const.mul (continuous_fst.comp continuous_snd))
    have hfderiv_eq : ∀ y : ℝ × ℝ × ℝ × ℝ, y.1 ^ 2 - 4 * y.2.1 < 0 →
        fderiv ℝ mom y =
          (lin4
            (y.2.2.2 ^ 2 / 2 - 3 * y.1 ^ 2 + 2 * y.2.1 + 2 * a4 * y.1 - a3)
            (2 * y.1 - a4 + a0 / y.2.1 ^ 2)
            (y.2.2.2)
            (y.2.2.1 + y.1 * y.2.2.2)).prod
          (lin4
            (-y.2.2.1 * y.2.2.2 - y.1 * y.2.2.2 ^ 2 + 2 * y.1 * y.2.1 - a4 * y.2.1 + a0 / y.2.1)
            (y.2.2.2 ^ 2 / 2 - 2 * y.2.1 + y.1 ^ 2 - a4 * y.1 + a3 - a0 * y.1 / y.2.1 ^ 2)
            (-y.2.2.1 - y.1 * y.2.2.2)
            (-y.1 * y.2.2.1 + (y.2.1 - y.1 ^ 2) * y.2.2.2)) := by
      intro y hy
      have hz_ne : y.2.1 ≠ 0 := by nlinarith
      have hrat := (hasFDerivAt_ratH46B4 a4 a3 a2 a0 y hz_ne).prodMk
        (hasFDerivAt_ratF46B4 a4 a3 a1 a0 y hz_ne)
      have hev : mom =ᶠ[nhds y] fun z => (ratH46B4 a4 a3 a2 a0 z, ratF46B4 a4 a3 a1 a0 z) := by
        filter_upwards [hopen.mem_nhds hy] with z hz
        exact hmom_eq z hz
      exact (hrat.congr_of_eventuallyEq hev).fderiv
    constructor
    · rintro ⟨⟨hreg, hnsurj⟩, hval⟩
      rw [hfderiv_eq x hreg] at hnsurj
      have hz_pos : 0 < x.2.1 := by nlinarith
      have hz_ne : x.2.1 ≠ 0 := ne_of_gt hz_pos
      have hp0 : x.2.2.1 = 0 ∧ x.2.2.2 = 0 := by
        by_contra hne
        have hdet : x.2.2.2 * (-x.1 * x.2.2.1 + (x.2.1 - x.1 ^ 2) * x.2.2.2) -
            (x.2.2.1 + x.1 * x.2.2.2) * (-x.2.2.1 - x.1 * x.2.2.2) ≠ 0 := by
          have hpos : x.2.2.2 * (-x.1 * x.2.2.1 + (x.2.1 - x.1 ^ 2) * x.2.2.2) -
              (x.2.2.1 + x.1 * x.2.2.2) * (-x.2.2.1 - x.1 * x.2.2.2) =
              (x.2.2.1 + x.1 * x.2.2.2 / 2) ^ 2 + (4 * x.2.1 - x.1 ^ 2) / 4 * x.2.2.2 ^ 2 := by ring
          rw [hpos]
          by_cases hp2 : x.2.2.2 = 0
          · have hp1 : x.2.2.1 ≠ 0 := fun h1 => hne ⟨h1, hp2⟩
            rw [hp2]; nlinarith [sq_pos_of_ne_zero hp1]
          · have h2 : 0 < (4 * x.2.1 - x.1 ^ 2) / 4 * x.2.2.2 ^ 2 := by
              have h4 : 0 < (4 * x.2.1 - x.1 ^ 2) / 4 := by linarith
              exact mul_pos h4 (sq_pos_of_ne_zero hp2)
            nlinarith [sq_nonneg (x.2.2.1 + x.1 * x.2.2.2 / 2)]
        apply hnsurj
        intro y
        rcases prod_surj_of_det_ne_zero hdet y with ⟨u, v, hu, hv⟩
        refine ⟨(0, 0, u, v), ?_⟩
        ext
        · simp [ContinuousLinearMap.prod_apply, lin4_apply]; linarith
        · simp [ContinuousLinearMap.prod_apply, lin4_apply]; linarith
      rcases hp0 with ⟨hp1, hp2⟩
      set A := -3 * x.1 ^ 2 + 2 * x.2.1 + 2 * a4 * x.1 - a3
      set B := 2 * x.1 - a4 + a0 / x.2.1 ^ 2
      have hAB0 : A = 0 ∧ B = 0 := by
        by_contra hne
        have hdet : A * (-2 * x.2.1 + x.1 ^ 2 - a4 * x.1 + a3 - a0 * x.1 / x.2.1 ^ 2) -
            B * (2 * x.1 * x.2.1 - a4 * x.2.1 + a0 / x.2.1) ≠ 0 := by
          have hrew : A * (-2 * x.2.1 + x.1 ^ 2 - a4 * x.1 + a3 - a0 * x.1 / x.2.1 ^ 2) -
              B * (2 * x.1 * x.2.1 - a4 * x.2.1 + a0 / x.2.1) =
              -((A + x.1 * B / 2) ^ 2 + (4 * x.2.1 - x.1 ^ 2) / 4 * B ^ 2) := by
            simp only [A, B]; field_simp [hz_ne]; ring
          rw [hrew]
          by_cases hB : B = 0
          · have hA : A ≠ 0 := fun h => hne ⟨h, hB⟩
            rw [hB]; nlinarith [sq_pos_of_ne_zero hA]
          · have h2 : 0 < (4 * x.2.1 - x.1 ^ 2) / 4 * B ^ 2 := by
              have h4 : 0 < (4 * x.2.1 - x.1 ^ 2) / 4 := by linarith
              exact mul_pos h4 (sq_pos_of_ne_zero hB)
            nlinarith [sq_nonneg (A + x.1 * B / 2)]
        apply hnsurj
        intro y
        rcases prod_surj_of_det_ne_zero hdet y with ⟨u, v, hu, hv⟩
        refine ⟨(u, v, 0, 0), ?_⟩
        ext
        · simp only [ContinuousLinearMap.prod_apply, lin4_apply, hp1, hp2]
          simpa only [A, B] using (by linarith : (0 ^ 2 / 2 - 3 * x.1 ^ 2 + 2 * x.2.1 + 2 * a4 * x.1 - a3) * u +
            (2 * x.1 - a4 + a0 / x.2.1 ^ 2) * v + 0 * 0 + (0 + x.1 * 0) * 0 = y.1)
        · simp only [ContinuousLinearMap.prod_apply, lin4_apply, hp1, hp2]
          simpa only [A, B] using (by linarith : (-0 * 0 - x.1 * 0 ^ 2 + 2 * x.1 * x.2.1 - a4 * x.2.1 + a0 / x.2.1) * u +
            (0 ^ 2 / 2 - 2 * x.2.1 + x.1 ^ 2 - a4 * x.1 + a3 - a0 * x.1 / x.2.1 ^ 2) * v +
            (-0 - x.1 * 0) * 0 + (-x.1 * 0 + (x.2.1 - x.1 ^ 2) * 0) * 0 = y.2)
      rcases hAB0 with ⟨hA0, hB0⟩
      have hz_eq : x.2.1 = (a3 + 3 * x.1 ^ 2 - 2 * a4 * x.1) / 2 := by
        simp only [A] at hA0; linarith
      have ha0_eq : -(2 * x.1 - a4) * x.2.1 ^ 2 = a0 := by
        simp only [B] at hB0
        field_simp [hz_ne] at hB0
        linarith
      refine ⟨x.1, ⟨?_, ?_⟩, ?_, ?_⟩
      · rwa [← hz_eq]
      · rwa [← hz_eq]
      · rcases x with ⟨w, z, p1, p2⟩
        simp only at hz_eq hp1 hp2
        simp [hz_eq, hp1, hp2]
      · rw [← hval]
        change mom x = _
        rw [hmom_eq x hreg]
        ext
        · change ratH46B4 a4 a3 a2 a0 x = _
          dsimp only [ratH46B4]
          have ha3_eq : a3 = 2 * x.2.1 - 3 * x.1 ^ 2 + 2 * a4 * x.1 := by linarith [hz_eq]
          rw [hp1, hp2, ← hz_eq, ← ha0_eq, ha3_eq]
          field_simp [hz_ne]
          ring
        · change ratF46B4 a4 a3 a1 a0 x = _
          dsimp only [ratF46B4]
          have ha3_eq : a3 = 2 * x.2.1 - 3 * x.1 ^ 2 + 2 * a4 * x.1 := by linarith [hz_eq]
          rw [hp1, hp2, ← hz_eq, ← ha0_eq, ha3_eq]
          field_simp [hz_ne]
          ring
    · rintro ⟨w, ⟨hreg, ha0_eq⟩, rfl, rfl⟩
      set z := (a3 + 3 * w ^ 2 - 2 * a4 * w) / 2
      have hz_pos : 0 < z := by nlinarith
      have hz_ne : z ≠ 0 := ne_of_gt hz_pos
      refine ⟨⟨hreg, ?_⟩, ?_⟩
      · rw [hfderiv_eq (w, z, 0, 0) hreg]
        intro hsurj
        rcases hsurj (1, 0) with ⟨dx, hdx⟩
        have h1 := congrArg Prod.fst hdx
        simp only [ContinuousLinearMap.prod_apply, lin4_apply] at h1
        have hA0 : (0 : ℝ) ^ 2 / 2 - 3 * w ^ 2 + 2 * z + 2 * a4 * w - a3 = 0 := by
          simp only [z]; ring
        have hB0 : 2 * w - a4 + a0 / z ^ 2 = 0 := by
          rw [← ha0_eq]; field_simp [hz_ne]; ring
        rw [hA0, hB0] at h1
        linarith
      · change mom (w, z, 0, 0) = _
        rw [hmom_eq (w, z, 0, 0) hreg]
        ext
        · change ratH46B4 a4 a3 a2 a0 (w, z, 0, 0) = _
          dsimp only [ratH46B4]
          have ha3_eq : a3 = 2 * z - 3 * w ^ 2 + 2 * a4 * w := by simp only [z]; ring
          rw [← ha0_eq, ha3_eq]; field_simp [hz_ne]; ring
        · change ratF46B4 a4 a3 a1 a0 (w, z, 0, 0) = _
          dsimp only [ratF46B4]
          have ha3_eq : a3 = 2 * z - 3 * w ^ 2 + 2 * a4 * w := by simp only [z]; ring
          rw [← ha0_eq, ha3_eq]; field_simp [hz_ne]; ring
  constructor
  · exact hpart1
  · intro value
    constructor
    · rintro ⟨x, hcrit, hval⟩
      rcases (hpart1 x value).mp ⟨hcrit, hval⟩ with ⟨w, ⟨hreg, ha0_eq⟩, _, hveq⟩
      set z := (a3 + 3 * w ^ 2 - 2 * a4 * w) / 2
      set r := 2 * w - a4
      have hdisc : 0 < 4 * z - w ^ 2 := by linarith
      set q : ℂ := ⟨-w / 2, Real.sqrt (4 * z - w ^ 2) / 2⟩
      have hsq : Real.sqrt (4 * z - w ^ 2) ^ 2 = 4 * z - w ^ 2 := Real.sq_sqrt (le_of_lt hdisc)
      have hq_quad : q ^ 2 + (w : ℂ) * q + (z : ℂ) = 0 := by
        apply Complex.ext
        · rw [sq]
          simp only [q, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_re]
          nlinarith [hsq]
        · rw [sq]
          simp only [q, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_im]
          ring
      have hP_eq : Polynomial.C value.1 * Polynomial.X ^ 2 - Polynomial.C value.2 * Polynomial.X - c =
          -((Polynomial.X ^ 2 + Polynomial.C w * Polynomial.X + Polynomial.C z) ^ 2 *
            (Polynomial.X - Polynomial.C r)) := by
        rw [hveq]
        conv_lhs => rw [poly_eq_quintic46B4 c hm hd]
        change Polynomial.C (a2 - 2 * w * z + r * (w ^ 2 + 2 * z)) * Polynomial.X ^ 2 -
          Polynomial.C (z ^ 2 - 2 * r * w * z - a1) * Polynomial.X -
          (Polynomial.X ^ 5 + Polynomial.C a4 * Polynomial.X ^ 4 +
            Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C a2 * Polynomial.X ^ 2 +
            Polynomial.C a1 * Polynomial.X + Polynomial.C a0) = _
        have ha3_eq : a3 = 2 * z - 3 * w ^ 2 + 2 * a4 * w := by simp only [z]; ring
        have ha4_eq : a4 = 2 * w - r := by simp only [r]; ring
        rw [← ha0_eq, ha3_eq, ha4_eq]
        simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
        ring
      refine ⟨q, ?_, ?_, ?_⟩
      · change Real.sqrt (4 * z - w ^ 2) / 2 ≠ 0
        have := Real.sqrt_pos.mpr hdisc
        positivity
      · rw [hP_eq]
        simp only [Polynomial.eval₂_neg, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_X]
        change -((q ^ 2 + (w : ℂ) * q + (z : ℂ)) ^ 2 * (q - (r : ℂ))) = 0
        rw [hq_quad]; ring
      · rw [hP_eq]
        simp only [Polynomial.derivative_neg, Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_C,
          Polynomial.derivative_X, Polynomial.eval₂_neg, Polynomial.eval₂_add,
          Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
          Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_zero]
        change -(((2 : ℂ) * (q ^ 2 + (w : ℂ) * q + (z : ℂ)) ^ 1 *
          ((2 : ℂ) * q ^ 1 * 1 + ((0 : ℂ) * q + (w : ℂ) * 1) + 0)) * (q - (r : ℂ)) +
          (q ^ 2 + (w : ℂ) * q + (z : ℂ)) ^ 2 * (1 - 0)) = 0
        rw [hq_quad]; ring
    · rintro ⟨q, hqim, hPq, hP'q⟩
      set w : ℝ := -2 * q.re
      set z : ℝ := q.re ^ 2 + q.im ^ 2
      have hreg : w ^ 2 - 4 * z < 0 := by
        have : w ^ 2 - 4 * z = -4 * q.im ^ 2 := by simp only [w, z]; ring
        rw [this]
        nlinarith [sq_pos_of_ne_zero hqim]
      set P : Polynomial ℝ :=
        Polynomial.C value.1 * Polynomial.X ^ 2 - Polynomial.C value.2 * Polynomial.X - c
      set Pc : Polynomial ℂ := P.map (algebraMap ℝ ℂ)
      have hPc_eval : ∀ u : ℂ, Pc.eval u = P.eval₂ (algebraMap ℝ ℂ) u := fun u =>
        Polynomial.eval_map (algebraMap ℝ ℂ) u
      have hPc_deriv : ∀ u : ℂ, Pc.derivative.eval u = P.derivative.eval₂ (algebraMap ℝ ℂ) u := by
        intro u
        simp only [Pc]
        rw [Polynomial.derivative_map, Polynomial.eval_map]
      have hroot_q : Pc.eval q = 0 := by rw [hPc_eval]; exact hPq
      have hdroot_q : Pc.derivative.eval q = 0 := by rw [hPc_deriv]; exact hP'q
      have hroot_qb : Pc.eval (starRingEnd ℂ q) = 0 := by
        rw [hPc_eval]
        have := congrArg (starRingEnd ℂ) hPq
        simpa [Polynomial.eval₂_map, Polynomial.aeval_def, map_zero,
          Polynomial.eval₂_at_apply] using
          (by
            have hconj : starRingEnd ℂ (P.eval₂ (algebraMap ℝ ℂ) q) =
                P.eval₂ ((starRingEnd ℂ).comp (algebraMap ℝ ℂ)) (starRingEnd ℂ q) :=
              Polynomial.hom_eval₂ P (algebraMap ℝ ℂ) (starRingEnd ℂ) q
            have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
              ext r; simp
            rw [hcomp] at hconj
            rw [← hconj, hPq, map_zero])
      have hdroot_qb : Pc.derivative.eval (starRingEnd ℂ q) = 0 := by
        rw [hPc_deriv]
        have hconj : starRingEnd ℂ (P.derivative.eval₂ (algebraMap ℝ ℂ) q) =
            P.derivative.eval₂ ((starRingEnd ℂ).comp (algebraMap ℝ ℂ)) (starRingEnd ℂ q) :=
          Polynomial.hom_eval₂ P.derivative (algebraMap ℝ ℂ) (starRingEnd ℂ) q
        have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
          ext r; simp
        rw [hcomp] at hconj
        rw [← hconj, hP'q, map_zero]
      have hq_ne_qb : q ≠ starRingEnd ℂ q := by
        intro heq
        have him := congrArg Complex.im heq
        simp at him
        exact hqim (by linarith)
      have hdvd_sq : ∀ u : ℂ, Pc.eval u = 0 → Pc.derivative.eval u = 0 →
          (Polynomial.X - Polynomial.C u) ^ 2 ∣ Pc := by
        intro u hu hdu
        rcases Polynomial.dvd_iff_isRoot.mpr hu with ⟨g, hg⟩
        have hdg := congrArg Polynomial.derivative hg
        simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul] at hdg
        have hev := congrArg (Polynomial.eval u) hdg
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
        rw [hdu] at hev
        rcases Polynomial.dvd_iff_isRoot.mpr hev.symm with ⟨h, hh⟩
        refine ⟨h, ?_⟩
        rw [hg, hh]; ring
      have h1 : (Polynomial.X - Polynomial.C q) ^ 2 ∣ Pc := hdvd_sq q hroot_q hdroot_q
      have h2 : (Polynomial.X - Polynomial.C (starRingEnd ℂ q)) ^ 2 ∣ Pc :=
        hdvd_sq (starRingEnd ℂ q) hroot_qb hdroot_qb
      have hcop : IsCoprime ((Polynomial.X - Polynomial.C q) ^ 2)
          ((Polynomial.X - Polynomial.C (starRingEnd ℂ q)) ^ 2) := by
        apply IsCoprime.pow
        have hne : q - starRingEnd ℂ q ≠ 0 := sub_ne_zero.mpr hq_ne_qb
        refine ⟨Polynomial.C (-(q - starRingEnd ℂ q)⁻¹), Polynomial.C ((q - starRingEnd ℂ q)⁻¹), ?_⟩
        have hC : Polynomial.C (-(q - starRingEnd ℂ q)⁻¹) * (Polynomial.X - Polynomial.C q) +
            Polynomial.C ((q - starRingEnd ℂ q)⁻¹) * (Polynomial.X - Polynomial.C (starRingEnd ℂ q)) =
            Polynomial.C ((q - starRingEnd ℂ q)⁻¹ * (q - starRingEnd ℂ q)) := by
          simp only [map_neg, map_mul, map_sub]; ring
        rw [hC, inv_mul_cancel₀ hne, map_one]
      have hprod_dvd : ((Polynomial.X - Polynomial.C q) *
          (Polynomial.X - Polynomial.C (starRingEnd ℂ q))) ^ 2 ∣ Pc := by
        rw [mul_pow]
        exact hcop.mul_dvd h1 h2
      have hQ_fac : (Polynomial.X - Polynomial.C q) *
          (Polynomial.X - Polynomial.C (starRingEnd ℂ q)) =
          Polynomial.X ^ 2 + Polynomial.C (w : ℂ) * Polynomial.X + Polynomial.C (z : ℂ) := by
        have hsum : q + starRingEnd ℂ q = (-w : ℂ) := by
          apply Complex.ext
          · simp [w]; ring
          · simp [w]
        have hmul : q * starRingEnd ℂ q = (z : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_apply]
          simp [z, sq]
        have : (Polynomial.X - Polynomial.C q) * (Polynomial.X - Polynomial.C (starRingEnd ℂ q)) =
            Polynomial.X ^ 2 - Polynomial.C (q + starRingEnd ℂ q) * Polynomial.X +
              Polynomial.C (q * starRingEnd ℂ q) := by
          simp only [map_add, map_mul]; ring
        rw [this, hsum, hmul, map_neg]
        ring
      rw [hQ_fac] at hprod_dvd
      rcases hprod_dvd with ⟨L, hL⟩
      have hPc_exp : Pc =
          -(Polynomial.X ^ 5 + Polynomial.C (a4 : ℂ) * Polynomial.X ^ 4 +
            Polynomial.C (a3 : ℂ) * Polynomial.X ^ 3 +
            Polynomial.C ((a2 - value.1 : ℝ) : ℂ) * Polynomial.X ^ 2 +
            Polynomial.C ((a1 + value.2 : ℝ) : ℂ) * Polynomial.X +
            Polynomial.C (a0 : ℂ)) := by
        have hc5 := poly_eq_quintic46B4 c hm hd
        simp only [Pc, P]
        rw [hc5]
        simp [a4, a3, a2, a1, a0]
        ring
      have hQ_monic : (Polynomial.X ^ 2 + Polynomial.C (w : ℂ) * Polynomial.X +
          Polynomial.C (z : ℂ)).Monic := by
        rw [← hQ_fac]
        exact (Polynomial.monic_X_sub_C q).mul (Polynomial.monic_X_sub_C (starRingEnd ℂ q))
      have hQ_deg : (Polynomial.X ^ 2 + Polynomial.C (w : ℂ) * Polynomial.X +
          Polynomial.C (z : ℂ)).natDegree = 2 := by
        rw [← hQ_fac]
        rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C q).ne_zero
          (Polynomial.monic_X_sub_C _).ne_zero, Polynomial.natDegree_X_sub_C,
          Polynomial.natDegree_X_sub_C]
      have hQ2_monic : ((Polynomial.X ^ 2 + Polynomial.C (w : ℂ) * Polynomial.X +
          Polynomial.C (z : ℂ)) ^ 2).Monic := hQ_monic.pow 2
      have hQ2_deg : ((Polynomial.X ^ 2 + Polynomial.C (w : ℂ) * Polynomial.X +
          Polynomial.C (z : ℂ)) ^ 2).natDegree = 4 := by
        rw [Polynomial.natDegree_pow, hQ_deg]
      have hPc_ne : Pc ≠ 0 := by
        intro h0
        have hc5 := congrArg (fun p : Polynomial ℂ => p.coeff 5) (h0.symm.trans hPc_exp)
        simp only [Polynomial.coeff_zero, Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc5
        norm_num at hc5
      have hL_ne : L ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hL; exact hPc_ne hL
      have hPc_deg : Pc.natDegree = 5 := by
        rw [hPc_exp, Polynomial.natDegree_neg]
        have hlt : (Polynomial.C (a4 : ℂ) * Polynomial.X ^ 4 +
            Polynomial.C (a3 : ℂ) * Polynomial.X ^ 3 +
            Polynomial.C ((a2 - value.1 : ℝ) : ℂ) * Polynomial.X ^ 2 +
            Polynomial.C ((a1 + value.2 : ℝ) : ℂ) * Polynomial.X +
            Polynomial.C (a0 : ℂ)).natDegree < (Polynomial.X ^ 5 : Polynomial ℂ).natDegree := by
          rw [Polynomial.natDegree_X_pow]
          compute_degree!
        have heq : Polynomial.X ^ 5 + Polynomial.C (a4 : ℂ) * Polynomial.X ^ 4 +
            Polynomial.C (a3 : ℂ) * Polynomial.X ^ 3 +
            Polynomial.C ((a2 - value.1 : ℝ) : ℂ) * Polynomial.X ^ 2 +
            Polynomial.C ((a1 + value.2 : ℝ) : ℂ) * Polynomial.X +
            Polynomial.C (a0 : ℂ) =
            Polynomial.X ^ 5 + (Polynomial.C (a4 : ℂ) * Polynomial.X ^ 4 +
              Polynomial.C (a3 : ℂ) * Polynomial.X ^ 3 +
              Polynomial.C ((a2 - value.1 : ℝ) : ℂ) * Polynomial.X ^ 2 +
              Polynomial.C ((a1 + value.2 : ℝ) : ℂ) * Polynomial.X +
              Polynomial.C (a0 : ℂ)) := by ring
        rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      have hL_deg : L.natDegree = 1 := by
        have hdeg := congrArg Polynomial.natDegree hL
        rw [hPc_deg, Polynomial.natDegree_mul hQ2_monic.ne_zero hL_ne, hQ2_deg] at hdeg
        omega
      have hL_eq : L = Polynomial.C (L.coeff 1) * Polynomial.X + Polynomial.C (L.coeff 0) := by
        ext n
        match n with
        | 0 => simp [Polynomial.coeff_X, Polynomial.coeff_C]
        | 1 => simp [Polynomial.coeff_X, Polynomial.coeff_C]
        | m + 2 =>
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_X, Polynomial.coeff_C]
      rw [hL_eq, hPc_exp] at hL
      set L1 := L.coeff 1
      set L0 := L.coeff 0
      have hc5 := congrArg (fun p : Polynomial ℂ => p.coeff 5) hL
      have hc4 := congrArg (fun p : Polynomial ℂ => p.coeff 4) hL
      have hc3 := congrArg (fun p : Polynomial ℂ => p.coeff 3) hL
      have hc2 := congrArg (fun p : Polynomial ℂ => p.coeff 2) hL
      have hc1 := congrArg (fun p : Polynomial ℂ => p.coeff 1) hL
      have hc0 := congrArg (fun p : Polynomial ℂ => p.coeff 0) hL
      have hexp : (Polynomial.X ^ 2 + Polynomial.C (w : ℂ) * Polynomial.X + Polynomial.C (z : ℂ)) ^ 2 *
          (Polynomial.C L1 * Polynomial.X + Polynomial.C L0) =
          Polynomial.C L1 * Polynomial.X ^ 5 +
          Polynomial.C (L0 + 2 * (w : ℂ) * L1) * Polynomial.X ^ 4 +
          Polynomial.C (2 * (w : ℂ) * L0 + ((w : ℂ) ^ 2 + 2 * (z : ℂ)) * L1) * Polynomial.X ^ 3 +
          Polynomial.C (((w : ℂ) ^ 2 + 2 * (z : ℂ)) * L0 + 2 * (w : ℂ) * (z : ℂ) * L1) * Polynomial.X ^ 2 +
          Polynomial.C (2 * (w : ℂ) * (z : ℂ) * L0 + (z : ℂ) ^ 2 * L1) * Polynomial.X +
          Polynomial.C ((z : ℂ) ^ 2 * L0) := by
        simp only [map_add, map_mul, map_pow, map_ofNat]; ring
      rw [hexp] at hc5 hc4 hc3 hc2 hc1 hc0
      simp only [Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
        ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add] at hc5 hc4 hc3 hc2 hc1 hc0
      have hL1 : L1 = -1 := by
        have : (-1 : ℂ) = L1 := by simpa using hc5
        exact this.symm
      have hL0 : L0 = ((2 * w - a4 : ℝ) : ℂ) := by
        rw [hL1] at hc4
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
        have h4 : -(a4 : ℂ) = L0 + 2 * (w : ℂ) * (-1) := by simpa using hc4
        linear_combination -h4
      rw [hL1, hL0] at hc3 hc2 hc1 hc0
      have hz_eq : z = (a3 + 3 * w ^ 2 - 2 * a4 * w) / 2 := by
        have hre := congrArg Complex.re hc3
        simp [sq] at hre
        linarith
      have ha0_eq : -(2 * w - a4) * z ^ 2 = a0 := by
        have hre := congrArg Complex.re hc0
        simp [sq] at hre
        linear_combination hre
      have hv1 : value.1 = a2 - 2 * w * z + (2 * w - a4) * (w ^ 2 + 2 * z) := by
        have hre := congrArg Complex.re hc2
        simp [sq] at hre
        linear_combination hre
      have hv2 : value.2 = z ^ 2 - 2 * (2 * w - a4) * w * z - a1 := by
        have hre := congrArg Complex.re hc1
        simp [sq] at hre
        linear_combination -hre
      have hv_eq : value = (a2 - 2 * w * ((a3 + 3 * w ^ 2 - 2 * a4 * w) / 2) +
            (2 * w - a4) * (w ^ 2 + 2 * ((a3 + 3 * w ^ 2 - 2 * a4 * w) / 2)),
          ((a3 + 3 * w ^ 2 - 2 * a4 * w) / 2) ^ 2 -
            2 * (2 * w - a4) * w * ((a3 + 3 * w ^ 2 - 2 * a4 * w) / 2) - a1) := by
        apply Prod.ext
        · rw [hv1, hz_eq]
        · rw [hv2, hz_eq]
      have hcand : (w ^ 2 - 4 * ((a3 + 3 * w ^ 2 - 2 * a4 * w) / 2) < 0 ∧
          -(2 * w - a4) * ((a3 + 3 * w ^ 2 - 2 * a4 * w) / 2) ^ 2 = a0) := by
        rw [← hz_eq]; exact ⟨hreg, ha0_eq⟩
      exact ⟨(w, (a3 + 3 * w ^ 2 - 2 * a4 * w) / 2, 0, 0),
        (hpart1 (w, (a3 + 3 * w ^ 2 - 2 * a4 * w) / 2, 0, 0) value).mpr ⟨w, hcand, rfl, hv_eq⟩⟩
