import Erdos725Articulo1.Enunciados

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

private noncomputable def inclusionIndices {k K : ℕ} (f : Fin k ↪ Fin K) : Matrix (Fin K) (Fin k) ℝ :=
  Matrix.of fun u i => if u = f i then 1 else 0

private theorem norma_inclusion {k K : ℕ} (hk : 0 < k) (f : Fin k ↪ Fin K) :
    ‖inclusionIndices f‖ = 1 := by
  haveI : NeZero k := ⟨hk.ne'⟩
  have he : (inclusionIndices f)ᵀ * inclusionIndices f = 1 := by
    ext i j
    simp [mul_apply,inclusionIndices,one_apply, f.injective.eq_iff,eq_comm]
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self (inclusionIndices f)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, he, norm_one] at hh
  nlinarith [norm_nonneg (inclusionIndices f)]

/-- La restricción a índices distintos en ambas coordenadas contrae la norma de operador. -/
theorem norma_restriccion {k K : ℕ} (hk : 0 < k) (D : Matrix (Fin K) (Fin K) ℝ)
    (f g : Fin k ↪ Fin K) : ‖D.submatrix f g‖ ≤ ‖D‖ := by
  have he : D.submatrix f g = (inclusionIndices f)ᵀ * D * inclusionIndices g := by
    ext i j
    simp [mul_apply,inclusionIndices,mul_ite,ite_mul]
  have ht : ‖(inclusionIndices f)ᵀ‖ = ‖inclusionIndices f‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose (inclusionIndices f)
  rw [he]
  calc
    _ ≤ ‖(inclusionIndices f)ᵀ * D‖ * ‖inclusionIndices g‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(inclusionIndices f)ᵀ‖ * ‖D‖) * ‖inclusionIndices g‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = _ := by rw [ht,norma_inclusion hk f,norma_inclusion hk g]; ring

theorem norma_le_orden_por_entrada {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hA : ∀ i j, |A i j| ≤ d) : ‖A‖ ≤ k*d := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  change (∑ i, (∑ j, A i j*x j)^2) ≤ _
  have hr (i : Fin k) : ∑ j, A i j^2 ≤ k*d^2 := calc
    _ ≤ ∑ _j : Fin k, d^2 := sum_le_sum (fun j _ => by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hd).mpr (hA i j))
    _ = _ := by simp
  calc
    _ ≤ ∑ i, (∑ j, A i j^2)*(∑ j, x j^2) := sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ ∑ _i : Fin k, ((k:ℝ)*d^2)*(∑ j, x j^2) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hr i) (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by simp; ring

/-- Perturbación relativa debida a los potenciales de escalado [ap_menores.tex:6–11]. -/
theorem error_potenciales {N H u v : ℝ} (hN : 0 < N) (hHN : 2*H ≤ N)
    (hu : |u| ≤ H/N) (hv : |v| ≤ H/N) :
    |Real.exp (u+v)-1| ≤ 4*H/N := by
  have he : |u+v| ≤ 2*H/N := (abs_add_le _ _).trans (by rw [mul_div_assoc]; linarith)
  have hsmall := he.trans ((div_le_one hN).mpr hHN)
  apply (Real.abs_exp_sub_one_le hsmall).trans
  calc
    _ ≤ 2*(2*H/N) := by linarith
    _ = _ := by ring

noncomputable def escalarMenor {k K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (f g : Fin k ↪ Fin K)
    (z y : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => Real.exp (z i) * D (f i) (g j) * Real.exp (y j)

/-- Pasaje cuantitativo de la cota de potenciales a la clase del menor [ap_menores.tex:54–76].
Las hipótesis sobre los potenciales y sobre la existencia del escalado proceden de A.15. -/
theorem clase_menor_de_potenciales {k K r : ℕ} (hk : 0 < k) (hK : K = k+r) (hr : r ≤ k)
    {D : Matrix (Fin K) (Fin K) ℝ} (f g : Fin k ↪ Fin K) (z y : Fin k → ℝ)
    {M γ H : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H) (h4 : 4*H ≤ K)
    (hsize : 2*(4*H*M+2*r) ≤ K*γ) (hD : D ∈ doublyStochastic ℝ (Fin K))
    (hc : ∀ i j, D i j ≤ M/K) (hgap : ‖D-U K‖ ≤ 1-γ)
    (hz : ∀ i, |z i| ≤ H/K) (hy : ∀ i, |y i| ≤ H/K)
    (hs : escalarMenor D f g z y ∈ doublyStochastic ℝ (Fin k)) :
    let D' := escalarMenor D f g z y
    let E := D'-U k-(D-U K).submatrix f g
    D' ∈ doublyStochastic ℝ (Fin k) ∧ (∀ i j, D' i j ≤ 2*M/k) ∧
    (∀ i j, |E i j| ≤ (4*H*M+2*r)/(K:ℝ)^2) ∧ ‖D'-U k‖ ≤ 1-γ/2 := by
  let D' := escalarMenor D f g z y
  let E := D'-U k-(D-U K).submatrix f g
  let A := 4*H*M+2*r
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hkK : (k:ℝ) ≤ K := by exact_mod_cast (show k≤K by omega)
  have hK0 : 0 < (K:ℝ) := hk0.trans_le hkK
  have hcast : (K:ℝ) = k+r := by exact_mod_cast hK
  have h2 : (K:ℝ) ≤ 2*k := by exact_mod_cast (show K ≤ 2*k by omega)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have herr (i j : Fin k) : |D' i j-D (f i) (g j)| ≤ 4*H*M/(K:ℝ)^2 := by
    have ht := error_potenciales hK0 (by linarith : 2*H ≤ (K:ℝ)) (hz i) (hy j)
    have hval : D' i j-D (f i) (g j) = (Real.exp (z i+y j)-1)*D (f i) (g j) := by
      dsimp [D',escalarMenor]
      rw [Real.exp_add]
      ring
    rw [hval,abs_mul,abs_of_nonneg (nonneg_of_mem_doublyStochastic hD)]
    exact (mul_le_mul ht (hc _ _) (nonneg_of_mem_doublyStochastic hD) (by positivity)).trans_eq (by ring)
  have hshift : 0 ≤ 1/(k:ℝ)-1/(K:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le hk0 hkK)
  have hshift' : 1/(k:ℝ)-1/(K:ℝ) ≤ 2*r/(K:ℝ)^2 := by
    have hz' : 1/(k:ℝ)-1/(K:ℝ) = (r:ℝ)/((k:ℝ)*K) := by field_simp; linarith
    rw [hz',div_le_div_iff₀ (mul_pos hk0 hK0) (sq_pos_of_pos hK0)]
    nlinarith [mul_nonneg (show 0 ≤ 2*(k:ℝ)-K by linarith) (mul_nonneg (Nat.cast_nonneg r) hK0.le)]
  have hentry (i j : Fin k) : |E i j| ≤ A/(K:ℝ)^2 := by
    have hval : E i j = (D' i j-D (f i) (g j))-(1/(k:ℝ)-1/(K:ℝ)) := by
      simp [E,U]; ring
    rw [hval]
    calc
      _ ≤ |D' i j-D (f i) (g j)|+|1/(k:ℝ)-1/(K:ℝ)| := abs_sub _ _
      _ ≤ 4*H*M/(K:ℝ)^2+2*r/(K:ℝ)^2 := add_le_add (herr i j) (by rwa [abs_of_nonneg hshift])
      _ = _ := by dsimp [A]; ring
  refine ⟨hs,?_,hentry,?_⟩
  · intro i j
    have herr' : 4*H*M/(K:ℝ)^2 ≤ M/K := by
      apply (div_le_iff₀ (sq_pos_of_pos hK0)).mpr
      have he : (M/K)*(K:ℝ)^2 = M*K := by field_simp
      rw [he]
      nlinarith [mul_le_mul_of_nonneg_right h4 hM]
    have htwo : 2*M/(K:ℝ) ≤ 2*M/k := div_le_div_of_nonneg_left (by positivity) hk0 hkK
    apply le_trans _ htwo
    rw [mul_div_assoc]
    linarith [(abs_le.mp (herr i j)).2,hc (f i) (g j)]
  · have hnE := norma_le_orden_por_entrada E (div_nonneg hA (sq_nonneg _)) hentry
    have hsmall : (k:ℝ)*(A/(K:ℝ)^2) ≤ γ/2 := calc
      _ ≤ (K:ℝ)*(A/(K:ℝ)^2) := mul_le_mul_of_nonneg_right hkK (div_nonneg hA (sq_nonneg _))
      _ = A/K := by field_simp
      _ ≤ _ := (div_le_iff₀ hK0).mpr (by dsimp [A]; linarith)
    change ‖D'-U k‖ ≤ _
    rw [show D'-U k = E+(D-U K).submatrix f g by dsimp [E]; abel]
    exact (norm_add_le _ _).trans (by linarith [(norma_restriccion hk (D-U K) f g).trans hgap])

private theorem diferencia_sumas_cuadrados {k K r : ℕ} (hK : K = k+r) (f : Fin k ↪ Fin K)
    (x : Fin K → ℝ) (y : Fin k → ℝ) {a b d : ℝ} (ha : 0 ≤ a)
    (hx : ∀ i, |x i| ≤ a) (hy : ∀ i, |y i| ≤ b) (hxy : ∀ i, |y i-x (f i)| ≤ d) :
    |∑ i, y i^2 - ∑ i, x i^2| ≤ k*(a+b)*d+r*a^2 := by
  let S := univ.map f
  have hmap : ∑ j ∈ S, x j^2 = ∑ i, x (f i)^2 := by simp [S]
  have hcard : Sᶜ.card = r := by simp [S,card_compl,hK]
  have hsplit := sum_add_sum_compl S (fun j => x j^2)
  rw [hmap] at hsplit
  have hmiss : ∑ j ∈ Sᶜ, x j^2 ≤ r*a^2 := calc
    _ ≤ ∑ _j ∈ Sᶜ, a^2 := sum_le_sum (fun i _ => by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ha).mpr (hx i))
    _ = _ := by simp [hcard]
  have hret : |∑ i, (y i^2-x (f i)^2)| ≤ k*(a+b)*d := calc
    _ ≤ ∑ i, |y i^2-x (f i)^2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, (a+b)*d := by
      apply sum_le_sum
      intro i _
      rw [sq_sub_sq,abs_mul]
      exact mul_le_mul ((abs_add_le _ _).trans (by linarith [hy i,hx (f i)])) (hxy i) (abs_nonneg _)
        (by linarith [abs_nonneg (y i), hy i])
    _ = _ := by simp [mul_assoc]
  have he : (∑ i, y i^2) - ∑ j, x j^2 = (∑ i, (y i^2-x (f i)^2)) - ∑ j ∈ Sᶜ, x j^2 := by
    rw [sum_sub_distrib,← hsplit]; ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (sum_nonneg fun j _ => sq_nonneg (x j))]
  exact add_le_add hret hmiss

/-- Cambio de las dos diagonales de Gram al retirar r filas y columnas [ap_menores.tex:62–65,85–88]. -/
theorem cambio_diagonales_menor {k K r : ℕ} (hk : 0 < k) (hK : K = k+r) (hr : r ≤ k)
    {D : Matrix (Fin K) (Fin K) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ} (f g : Fin k ↪ Fin K)
    {M A : ℝ} (hM : 1 ≤ M) (hA : 0 ≤ A) (hD : D ∈ doublyStochastic ℝ (Fin K))
    (hQ : Q ∈ doublyStochastic ℝ (Fin k)) (hu : ∀ i j, D i j ≤ M/K)
    (hv : ∀ i j, Q i j ≤ 2*M/k)
    (hnear : ∀ i j, |(Q-U k) i j-(D-U K) (f i) (g j)| ≤ A/(K:ℝ)^2)
    (i j : Fin k) :
    let b := D-U K
    let b' := Q-U k
    |((b')ᵀ*b') j j-(bᵀ*b) (g j) (g j)| + |(b'*(b')ᵀ) i i-(b*bᵀ) (f i) (f i)| ≤
      (2*(5*M*A+r*M^2))/(K:ℝ)^2 := by
  let b := D-U K
  let b' := Q-U k
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hkK : (k:ℝ) ≤ K := by exact_mod_cast (show k≤K by omega)
  have hK0 : 0 < (K:ℝ) := hk0.trans_le hkK
  have h2 : (K:ℝ) ≤ 2*k := by exact_mod_cast (show K ≤ 2*k by omega)
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hlarge (u v : Fin K) : |b u v| ≤ M/K := by
    change |D u v - 1/(K:ℝ)| ≤ _
    exact abs_le.mpr ⟨by linarith [div_le_div_of_nonneg_right hM hK0.le,
      nonneg_of_mem_doublyStochastic hD (i:=u) (j:=v)], by linarith [hu u v,one_div_pos.mpr hK0]⟩
  have hdouble : 2*M/k ≤ 4*M/K := (div_le_div_iff₀ hk0 hK0).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left h2 hM0])
  have hsmall (u v : Fin k) : |b' u v| ≤ 4*M/K := by
    change |Q u v - 1/(k:ℝ)| ≤ _
    apply le_trans _ hdouble
    have hlo : 1/(k:ℝ) ≤ 2*M/k := div_le_div_of_nonneg_right (by linarith) hk0.le
    exact abs_le.mpr ⟨by linarith [nonneg_of_mem_doublyStochastic hQ (i:=u) (j:=v)],
      by linarith [hv u v, one_div_pos.mpr hk0]⟩
  have hcol := diferencia_sumas_cuadrados hK f (fun u => b u (g j)) (fun u => b' u j)
    (by positivity : 0 ≤ M/K) (fun u => hlarge u _) (fun u => hsmall u j)
    (fun u => hnear u j)
  have hrow := diferencia_sumas_cuadrados hK g (fun v => b (f i) v) (fun v => b' i v)
    (by positivity : 0 ≤ M/K) (fun v => hlarge _ v) (fun v => hsmall i v)
    (fun v => hnear i v)
  have hkbound : (k:ℝ)*(M/K+4*M/K)*(A/(K:ℝ)^2)+r*(M/K)^2 ≤ (5*M*A+r*M^2)/(K:ℝ)^2 := calc
    _ ≤ (K:ℝ)*(M/K+4*M/K)*(A/(K:ℝ)^2)+r*(M/K)^2 := by gcongr
    _ = _ := by field_simp; ring
  change |((b')ᵀ*b') j j - (bᵀ*b) (g j) (g j)| + |(b'*(b')ᵀ) i i-(b*bᵀ) (f i) (f i)| ≤ _
  simp only [Matrix.mul_apply,transpose_apply,← sq]
  have hsum := add_le_add (hcol.trans hkbound) (hrow.trans hkbound)
  convert hsum using 1
  ring

end Erdos725.Articulo1
