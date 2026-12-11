import Target

open Matrix ComplexOrder
open scoped MatrixOrder

-- Summing the matrix-unit sandwiches keeps only the trace.
private lemma matrixUnitSum {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (∑ p : Fin n × Fin n, single p.1 p.2 1 * X * single p.2 p.1 1) =
      X.trace • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [Fintype.sum_prod_type]
  simp only [single_mul_mul_single, one_mul, mul_one]
  have rowSum (i : Fin n) : (∑ j, single i i (X j j)) = single i i X.trace :=
    (map_sum (singleAddMonoidHom i i) (fun j => X j j) Finset.univ).symm
  simp_rw [rowSum]
  rw [sum_single_eq_diagonal]
  ext i j
  by_cases h : i = j <;> simp [h]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n P τ₀ τ₁ η₀ η₁ ω hP hPstar _ _ hη₀ hη₁ hω hτ₀ hτ₁ hSupp₀ hSupp₁
  let Q := 1 - P
  have hQstar : Qᴴ = Q := by simp [Q, hPstar]
  have hQP : Q * P = 0 := by simp [Q, sub_mul, hP]
  have hPQ : P * Q = 0 := by simp [Q, mul_sub, hP]
  have hQQ : Q * Q = Q := by
    change Q * (1 - P) = Q
    rw [mul_sub, mul_one, hQP, sub_zero]
  let B := CFC.sqrt ω
  have hBstar : Bᴴ = B := (CFC.sqrt_nonneg ω).posSemidef.1.eq
  have hBB : Bᴴ * B = ω := by
    rw [hBstar, ← sq]
    exact CFC.sq_sqrt ω hω.1.nonneg
  -- The extra Kraus operator preserves the range of P.
  let F : Option (Fin n × Fin n) → Matrix (Fin n) (Fin n) ℂ
    | none => P
    | some (i, j) => Bᴴ * single i j 1 * Q
  let e := Fintype.equivFin (Option (Fin n × Fin n))
  let K := fun i => F (e.symm i)
  have reindex (f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :
      (∑ i, f (K i)) = f P + ∑ p : Fin n × Fin n, f (F (some p)) := by
    rw [Fintype.sum_equiv e.symm (fun i => f (K i)) (fun a => f (F a)) (fun _ => rfl)]
    exact Fintype.sum_option _
  have Fstar (p : Fin n × Fin n) : (F (some p))ᴴ = Q * single p.2 p.1 1 * B := by
    simp [F, conjTranspose_mul, conjTranspose_single, hQstar, mul_assoc]
  have channel (X : Matrix (Fin n) (Fin n) ℂ) :
      sltKraus K X = P * X * P + (Q * X * Q).trace • ω := by
    change (∑ i, K i * X * (K i)ᴴ) = _
    rw [reindex (fun A => A * X * Aᴴ), hPstar]
    congr 1
    calc
      _ = ∑ p : Fin n × Fin n,
          Bᴴ * (single p.1 p.2 1 * (Q * X * Q) * single p.2 p.1 1) * B := by
            apply Finset.sum_congr rfl
            intro p _
            rw [Fstar]
            simp only [F, mul_assoc]
      _ = Bᴴ * ((Q * X * Q).trace • 1) * B := by
            rw [← Matrix.sum_mul, ← Matrix.mul_sum, matrixUnitSum]
      _ = _ := by rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, hBB]
  refine ⟨_, K, ?_, ?_⟩
  · change (∑ i, (K i)ᴴ * K i) = 1
    rw [reindex (fun A => Aᴴ * A), hPstar, hP]
    calc
      _ = P + ∑ p : Fin n × Fin n,
          Q * (single p.2 p.1 1 * ω * single p.1 p.2 1) * Q := by
            congr 1
            apply Finset.sum_congr rfl
            intro p _
            rw [Fstar, ← hBB]
            simp only [F, hBstar, mul_assoc]
      _ = P + Q := by
            rw [← Matrix.sum_mul, ← Matrix.mul_sum]
            rw [Fintype.sum_prod_type_right]
            rw [← Fintype.sum_prod_type' (fun j i : Fin n =>
              single j i (1 : ℂ) * ω * single i j 1)]
            rw [matrixUnitSum, hω.2, one_smul, mul_one, hQQ]
      _ = 1 := by simp [Q]
  · have fixes (X : Matrix (Fin n) (Fin n) ℂ) (hX : P * X * P = X) :
        sltKraus K X = X := by
      have vanish : Q * X * Q = 0 := by
        calc
          _ = Q * (P * X * P) * Q := by rw [hX]
          _ = (Q * P) * X * P * Q := by simp only [mul_assoc]
          _ = 0 := by simp [hQP]
      rw [channel, hX, vanish]
      simp
    have erases (X : Matrix (Fin n) (Fin n) ℂ)
        (hX : Q * X * Q = X) (hTrace : X.trace = 1) : sltKraus K X = ω := by
      have vanish : P * X * P = 0 := by
        calc
          _ = P * (Q * X * Q) * P := by rw [hX]
          _ = (P * Q) * X * Q * P := by simp only [mul_assoc]
          _ = 0 := by simp [hPQ]
      rw [channel, hX, hTrace, vanish, one_smul, zero_add]
    exact ⟨fixes τ₀ hτ₀, fixes τ₁ hτ₁, erases η₀ hSupp₀ hη₀.2, erases η₁ hSupp₁ hη₁.2⟩
