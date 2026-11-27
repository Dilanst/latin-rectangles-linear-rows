import Erdos725Articulo1.CierreEstatica
import Erdos725Articulo1.GammaF4
import Erdos725Articulo1.Coeficiente

open Set MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

theorem detNormal_le_uno {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (h : ‖D-U K‖ < 1) :
    detNormal D ≤ 1 := by
  let A := D-U K
  let B := Aᵀ*A
  let H := (gram_semidefinida A).isHermitian
  have hd : detNormal D = B.charpoly.eval 1 := by simp [eval_charpoly,detNormal,B,A]
  rw [hd,H.charpoly_eq]
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,RCLike.ofReal_real_eq_id,
    id_eq]
  apply Finset.prod_le_one
  · intro i _
    have hv := (espectro_gram A i).2
    have hn : ‖A‖ < 1 := h
    have ha : 0≤‖A‖ := norm_nonneg A
    nlinarith only [hv,mul_nonneg (sub_nonneg.mpr hn.le) (show 0≤1+‖A‖ by linarith)]
  · intro i _
    exact sub_le_self _ (espectro_gram A i).1

theorem cota_exponencial_cuadratica {c C N : ℝ} (hc : 0<c) (hN : 0<N) :
    Real.exp (-c*N+C*Real.sqrt N) ≤ (16*Real.exp (C^2/(2*c))/c^2)/N^2 := by
  have hyoung : C*Real.sqrt N ≤ c*N/2 + C^2/(2*c) := by
    apply (mul_le_mul_iff_of_pos_right (show 0<2*c by positivity)).mp
    have hsq := sq_nonneg (c*Real.sqrt N-C)
    rw [sub_sq,mul_pow,Real.sq_sqrt hN.le] at hsq
    rw [add_mul, div_mul_cancel₀ _ (by positivity : 2*c ≠ 0)]
    nlinarith only [hsq]
  have h1 : c*N/4 ≤ Real.exp (c*N/4) := by linarith [Real.add_one_le_exp (c*N/4)]
  have h2 := pow_le_pow_left₀ (by positivity : 0≤c*N/4) h1 2
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2
  have hp : Real.exp (-(c*N/2)) ≤ (16/c^2)/N^2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hN)).mpr
    rw [show 16/c^2*Real.exp (c*N/2) = (16*Real.exp (c*N/2))/c^2 by ring]
    apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
    convert (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤16)) using 1 <;> ring_nf
  calc
    _ ≤ Real.exp (-(c*N/2)+C^2/(2*c)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := Real.exp_add _ _
    _ ≤ (16/c^2/N^2)*Real.exp (C^2/(2*c)) := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = _ := by ring

/-- La cota exponencial (F4) produce la hipótesis exterior de la media estática
con una constante uniforme explícita. -/
theorem cola_estatica_de_F4 (K : ℕ) (D : Matrix (Fin K) (Fin K) ℝ) {γ C : ℝ}
    (hγ : 0<γ) (hK : 0<K) (hdet : detNormal D ≤ 1)
    (hF4 : (∫ t in exteriorGamma K (γ/4), |polinomioMenores (D-U K) ((K:ℝ)/t)| * densidadGamma K t)
      ≤ 3*Real.exp (-γ^2*K/400+C*Real.sqrt K)) :
    mediaGamma K (fun t => if γ/4 < |(K:ℝ)/t-1| then |integrandoEstatico D t| else 0) ≤
      (48*Real.exp (C^2/(2*(γ^2/400)))/(γ^2/400)^2)/(K:ℝ)^2 := by
  let S := exteriorGamma K (γ/4)
  let J := fun t : ℝ => |polinomioMenores (D-U K) ((K:ℝ)/t)| * densidadGamma K t
  have h0 : S ⊆ Ioi 0 := fun _ ht => ht.1
  have he : mediaGamma K (fun t => if γ/4 < |(K:ℝ)/t-1| then |integrandoEstatico D t| else 0) =
      Real.sqrt (detNormal D) * ∫ t in S, J t := by
    rw [← integral_const_mul]
    unfold mediaGamma
    rw [← inter_eq_right.mpr h0,← setIntegral_indicator (exteriorGamma_medible K (γ/4))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    by_cases hw : γ/4 < |(K:ℝ)/t-1|
    · have htS : t ∈ exteriorGamma K (γ/4) := ⟨ht,hw⟩
      simp [hw,indicator_of_mem htS,integrandoEstatico,J,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),densidadGamma]
      ring
    · have htS : t ∉ exteriorGamma K (γ/4) := fun h => hw h.2
      simp [hw,indicator_of_notMem htS]
  rw [he]
  have hI : 0 ≤ ∫ t in S, J t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (exteriorGamma_medible K (γ/4))] with t ht
    have ht0 : 0<t := ht.1
    dsimp [J,densidadGamma]; positivity
  have hs : Real.sqrt (detNormal D) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hdet
  apply (mul_le_of_le_one_left hI hs).trans (hF4.trans _)
  have h := cota_exponencial_cuadratica (c:=γ^2/400) (C:=C) (N:=(K:ℝ)) (by positivity) (by exact_mod_cast hK)
  convert mul_le_mul_of_nonneg_left h (show (0:ℝ)≤3 by norm_num) using 1 <;> ring_nf

end Erdos725.Articulo1
