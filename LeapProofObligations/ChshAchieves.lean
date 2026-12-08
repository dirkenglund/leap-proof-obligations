import LeapProofObligations.Definitions

open scoped Real Matrix BigOperators
open Matrix

namespace Leap

private theorem zero_ne_one_fin2 : (0 : Fin 2) ≠ 1 := by decide
private theorem one_ne_zero_fin2 : (1 : Fin 2) ≠ 0 := by decide

-- A real symmetric qubit projector, embedded in complex matrices.
-- The observable with Bloch coordinates (u,v) is u Z + v X.
private noncomputable def chshP (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    ((if i = j then (if i = 0 then (1 + u) / 2 else (1 - u) / 2)
      else v / 2 : ℝ) : ℂ)

private theorem chshP_herm (u v : ℝ) : (chshP u v).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) only [chshP, Matrix.of_apply,
      Complex.star_def, Complex.conj_ofReal, eq_self, ite_true, ite_false]

private theorem chshP_idem (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
    chshP u v * chshP u v = chshP u v := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp (config := { decide := true }) only [Matrix.mul_apply, Fin.sum_univ_two,
      chshP, Matrix.of_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      ite_true, ite_false] <;>
    norm_num <;> nlinarith [h]

private theorem chshP_complete (u v : ℝ) :
    chshP u v + chshP (-u) (-v) = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp (config := { decide := true }) only [Matrix.add_apply, Matrix.one_apply,
      chshP, Matrix.of_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im, ite_true, ite_false] <;> ring

private noncomputable def chshStrategy (u v : Fin 2 → ℝ)
    (h : ∀ x, u x ^ 2 + v x ^ 2 = 1) : ProjStrategy where
  P x a := if a = 0 then chshP (u x) (v x) else chshP (-u x) (-v x)
  herm x a := by
    by_cases ha : a = 0
    · simp only [ite_eq_left ha]
      exact chshP_herm _ _
    · simp only [ite_eq_right ha]
      exact chshP_herm _ _
  idem x a := by
    by_cases ha : a = 0
    · simp only [ite_eq_left ha]
      exact chshP_idem _ _ (h x)
    · simp only [ite_eq_right ha]
      apply chshP_idem
      nlinarith [h x]
  complete x := by
    simpa only [eq_self, ite_true, one_ne_zero_fin2, ite_false] using
      chshP_complete (u x) (v x)

-- Compute the Born expression on the repository's actual Bell state.
-- The formula holds algebraically even before imposing unit Bloch vectors.
set_option maxHeartbeats 1000000 in
private theorem chshBorn (u v w z : ℝ) :
    (star phiPlus ⬝ᵥ (Matrix.kroneckerMap (· * ·) (chshP u v) (chshP w z))
      *ᵥ phiPlus).re = (1 + u * w + v * z) / 4 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  have hi : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp [hne]
    nlinarith [hs]
  let t : ℝ := Real.sqrt 2 / 2
  have ht : t * t = 1 / 2 := by
    dsimp [t]
    nlinarith [hs]
  have hc : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (t : ℂ) := by
    rw [← Complex.ofReal_inv, hi]
  have hp : phiPlus = fun p =>
      ((if p.1 = p.2 then t else 0 : ℝ) : ℂ) := by
    funext p
    by_cases h : p.1 = p.2
    · simp only [phiPlus, ite_eq_left h, hc]
    · simp only [phiPlus, ite_eq_right h, Complex.ofReal_zero]
  calc
    _ = (t * t) * ((1 + u * w + v * z) / 2) := by
      rw [hp]
      simp (config := { decide := true }) only [dotProduct, Matrix.mulVec_apply_eq_sum,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
        Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
        chshP, Matrix.of_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ite_true, ite_false]
      ring
    _ = (1 + u * w + v * z) / 4 := by rw [ht]; ring

-- Expectation of (-1)^(a+b), explicitly formed from the four Born probabilities.
private noncomputable def chshCorr (u v w z : ℝ) : ℝ :=
  let p := fun (u v w z : ℝ) =>
    (star phiPlus ⬝ᵥ (Matrix.kroneckerMap (· * ·) (chshP u v) (chshP w z))
      *ᵥ phiPlus).re
  p u v w z + p (-u) (-v) (-w) (-z) - p u v (-w) (-z) - p (-u) (-v) w z

private theorem chshCorr_formula (u v w z : ℝ) :
    chshCorr u v w z = u * w + v * z := by
  simp only [chshCorr, chshBorn]
  ring

private noncomputable def chshR : ℝ := Real.sqrt 2 / 2

private theorem chshR_sq : chshR ^ 2 = 1 / 2 := by
  have h : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold chshR
  nlinarith [h]

-- The four requested correlations, in order 00, 01, 10, 11.
private theorem chsh_four_correlations :
    chshCorr 1 0 chshR chshR = chshR ∧
    chshCorr 1 0 chshR (-chshR) = chshR ∧
    chshCorr 0 1 chshR chshR = chshR ∧
    chshCorr 0 1 chshR (-chshR) = -chshR := by
  simp [chshCorr_formula]

private noncomputable def chshAlice : ProjStrategy :=
  chshStrategy (fun x => if x = 0 then 1 else 0)
    (fun x => if x = 0 then 0 else 1) (by
      intro x
      by_cases hx : x = 0 <;> simp [hx])

private noncomputable def chshBob : ProjStrategy :=
  chshStrategy (fun _ => chshR) (fun x => if x = 0 then chshR else -chshR) (by
    intro x
    by_cases hx : x = 0 <;> simp only [hx, ite_true, ite_false, neg_sq] <;>
      linarith [chshR_sq])

-- Expand only the four question pairs and their four outcome pairs.
-- Explicit finite arithmetic prevents dependence on a Fin norm_num extension.
private theorem chsh_win_from_correlations :
    chshWin chshAlice chshBob = 1 / 2 +
      (chshCorr 1 0 chshR chshR + chshCorr 1 0 chshR (-chshR) +
        chshCorr 0 1 chshR chshR - chshCorr 0 1 chshR (-chshR)) / 8 := by
  have a00 : (0 : Fin 2) + 0 = 0 := by decide
  have a01 : (0 : Fin 2) + 1 = 1 := by decide
  have a10 : (1 : Fin 2) + 0 = 1 := by decide
  have a11 : (1 : Fin 2) + 1 = 0 := by decide
  have m00 : (0 : Fin 2) * 0 = 0 := by decide
  have m01 : (0 : Fin 2) * 1 = 0 := by decide
  have m10 : (1 : Fin 2) * 0 = 0 := by decide
  have m11 : (1 : Fin 2) * 1 = 1 := by decide
  simp only [chshWin, Fin.sum_univ_two, a00, a01, a10, a11, m00, m01, m10, m11,
    zero_ne_one_fin2, one_ne_zero_fin2, eq_self, ite_true, ite_false,
    chshAlice, chshBob, chshStrategy, chshBorn, chshCorr_formula]
  ring

private theorem chsh_win_exact : chshWin chshAlice chshBob = (1 + chshR) / 2 := by
  obtain ⟨h00, h01, h10, h11⟩ := chsh_four_correlations
  rw [chsh_win_from_correlations, h00, h01, h10, h11]
  ring

private theorem chsh_cos_exact : (1 + chshR) / 2 = Real.cos (π / 8) ^ 2 := by
  rw [Real.cos_sq]
  rw [show 2 * (π / 8) = π / 4 by ring, Real.cos_pi_div_four]
  unfold chshR
  ring

/-- Wilde Ex 3.6.4: some projective qubit strategy on |Φ⁺⟩ wins CHSH with probability cos²(π/8). -/
theorem chsh_achieves : ∃ SA SB : ProjStrategy, chshWin SA SB = Real.cos (π / 8) ^ 2 := by
  exact ⟨chshAlice, chshBob, chsh_win_exact.trans chsh_cos_exact⟩

end Leap

#print axioms Leap.chsh_achieves
