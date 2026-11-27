import Erdos725Articulo1.DeltaExacta

open Matrix Finset
namespace Erdos725.Articulo1

private theorem energia_solucion {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    {γ : ℝ} (hγ : 0<γ) (hgap : ∀ z, γ*(∑ i,z i^2)≤formaLineas A z)
    (z y : ι → ℝ) (he : A *ᵥ z=y) :
    γ^2*(∑ i,z i^2)≤Fintype.card ι*‖y‖^2 := by
  have hh := hgap z
  have hf : formaLineas A z=z ⬝ᵥ y := by
    conv_rhs => rw [← he]
    simp only [formaLineas,dotProduct,mulVec,mul_sum,mul_assoc]
  rw [hf] at hh
  have hy : (∑ i,y i^2)≤Fintype.card ι*‖y‖^2 := calc
    _ ≤ ∑ _ : ι,‖y‖^2 := sum_le_sum fun i _ => by simpa using pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm y i) 2
    _ = _ := by simp
  have hev : 2*γ*(z ⬝ᵥ y)≤ γ^2*(∑ i,z i^2)+∑ i,y i^2 := by
    simp only [dotProduct,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (γ*z i-y i)]
  nlinarith only [mul_le_mul_of_nonneg_left hh hγ.le,hev,hy]

private theorem accion_fila_energia {ι : Type*} [Fintype ι] (u z : ι → ℝ) {γ R T S : ℝ}
    (hg : 0<γ) (hR : 0≤R) (_hT : 0≤T) (hS : 0≤S)
    (hu : ∑ i,u i^2≤S) (hz : γ^2*(∑ i,z i^2)≤T)
    (hprod : S*T≤R^2) : |u ⬝ᵥ z|≤R/γ := by
  rw [le_div_iff₀ hg]
  have h := sum_mul_sq_le_sq_mul_sq univ u z
  have hp := mul_le_mul hu hz (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) hS
  have hc := mul_le_mul_of_nonneg_left h (sq_nonneg γ)
  have hp' : (|u ⬝ᵥ z| *γ)^2 ≤ R^2 := by
    rw [mul_pow,sq_abs]
    change (∑ i,u i*z i)^2*γ^2≤_
    nlinarith only [hc,hp,hprod]
  nlinarith only [hp',hR,mul_nonneg (abs_nonneg (u ⬝ᵥ z)) hg.le]

/-- Constante del paso de la norma euclídea a la norma supremo en el centro de Newton de A.8.
La afirmación usa las cotas de masas del centro de ap_punto.tex:35–45. -/
theorem norma_newton_torre {n : ℕ} (hn : 0<n) (w : Matrix (Fin n) (Fin n) ℝ) {M γ : ℝ}
    (hM : 1≤M) (hγ : 0<γ) (hgap : ∀ z, γ*(∑ i,z i^2)≤formaLineas (hessianoAjustado w) z)
    (hp : ∀ i j, 0 ≤ masaBloque w i j ∧ masaBloque w i j≤(102/100)*M/n)
    (hm : ∀ i, 1≤∑ j,masaBloque w i j ∧ (∑ j,masaBloque w i j)≤102/100)
    (y : Fin n ⊕ Fin n → ℝ) :
    ‖(hessianoAjustado w)⁻¹ *ᵥ y‖ ≤ (1+(1+(3/2)*Real.sqrt M)/γ)*‖y‖ := by
  let z := (hessianoAjustado w)⁻¹ *ᵥ y
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hm0 : 0≤M := le_trans zero_le_one hM
  have he : hessianoAjustado w *ᵥ z=y := by
    rw [show z=(hessianoAjustado w)⁻¹ *ᵥ y from rfl,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (det_hessiano_pos_de_brecha w hγ hgap).ne'),one_mulVec]
  have hz := energia_solucion _ hγ hgap _ _ he
  have hcard : (Fintype.card (Fin n ⊕ Fin n):ℝ)=2*n := by simp [Fintype.card_sum]; ring
  rw [hcard] at hz
  have hv (a : Fin n ⊕ Fin n) : |mediaSignada n a ⬝ᵥ z| ≤ ‖y‖/γ := by
    refine accion_fila_energia _ _ hγ (norm_nonneg _) (by positivity : 0≤2*(n:ℝ)*‖y‖^2)
      (by positivity : 0≤1/(2*(n:ℝ))) ?_ hz ?_
    · have hsg (i : Fin n ⊕ Fin n) : (signoLinea i)^2=1 := by cases i <;> norm_num [signoLinea]
      simp only [mediaSignada,Matrix.of_apply,div_pow,mul_pow,hsg,one_mul,sum_const,card_univ,
        nsmul_eq_mul,hcard]
      field_simp
      rfl
    · field_simp
      rfl
  have hw (a : Fin n ⊕ Fin n) : |masaBloque w a ⬝ᵥ z|≤(3/2*Real.sqrt M*‖y‖)/γ := by
    refine accion_fila_energia _ _ hγ (by positivity) (by positivity : 0≤2*(n:ℝ)*‖y‖^2)
      (by positivity : 0≤(102/100:ℝ)*M/n*(102/100)) ?_ hz ?_
    · calc
        _ ≤ ∑ i, (102/100:ℝ)*M/n*masaBloque w a i := sum_le_sum fun i _ => by
          nlinarith only [mul_le_mul_of_nonneg_right (hp a i).2 (hp a i).1]
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hm a).2 (by positivity)
    · rw [show (3/2*Real.sqrt M*‖y‖)^2=(9/4)*M*‖y‖^2 by rw [mul_pow,mul_pow,Real.sq_sqrt hm0]; ring]
      field_simp
      nlinarith [mul_nonneg (mul_nonneg hm0 hn0.le) (sq_nonneg ‖y‖)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  have hrow := congrFun he a
  simp only [hessianoAjustado,add_mulVec,Pi.add_apply] at hrow
  have hd : (Matrix.diagonal (fun i => ∑ j, masaBloque w i j) *ᵥ z) a = (∑ j,masaBloque w a j)*z a := by
    simp [mulVec,dotProduct,diagonal_apply,ite_mul]
  rw [hd] at hrow
  change (∑ i,masaBloque w a i)*z a + masaBloque w a ⬝ᵥ z + mediaSignada n a ⬝ᵥ z=y a at hrow
  have hsum : |(∑ i,masaBloque w a i)*z a|≤‖y‖+(3/2*Real.sqrt M*‖y‖)/γ+‖y‖/γ := by
    rw [show (∑ i,masaBloque w a i)*z a=y a-masaBloque w a ⬝ᵥ z-mediaSignada n a ⬝ᵥ z by linarith only [hrow]]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (norm_le_pi_norm y a) (hw a))) (hv a))
  change |z a|≤_
  calc
    _ ≤ |(∑ i,masaBloque w a i)*z a| := by
      rw [abs_mul,abs_of_nonneg ((hm a).1.trans' zero_le_one)]
      exact le_mul_of_one_le_left (abs_nonneg _) (hm a).1
    _ ≤ _ := hsum.trans_eq (by ring)

end Erdos725.Articulo1
