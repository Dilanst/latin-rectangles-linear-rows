import Erdos725Articulo1.AnaliticaCoef
import Erdos725Articulo1.RaizReal
import Erdos725Articulo1.TaylorVentana

open Finset Matrix Metric
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo1

theorem margenes_centrados_traza {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M : ℝ} (hm : ∀ i j, D i j ≤ M/n) :
    (∀ i, ∑ j, (D-U n) i j=0) ∧ (∀ j, ∑ i, (D-U n) i j=0) ∧ ((D-U n)ᵀ*(D-U n)).trace≤M := by
  obtain ⟨_,hf,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
  have hN : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  refine ⟨fun i => by simp [U,sum_sub_distrib,hf,hN], fun j => by simp [U,sum_sub_distrib,hc,hN],?_⟩
  simp only [trace,diag_apply,mul_apply,transpose_apply,Matrix.sub_apply,U,Matrix.of_apply,← sq]
  rw [sum_comm]
  exact (sum_le_sum (fun i _ => Propagador.fila_centrada hn hD hm i)).trans_eq (by simp; field_simp)

theorem det_normal_en_unidad {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (hg : ‖D-U K‖<1) :
    0<detNormal D ∧ detNormal D≤1 := by
  let b := D-U K
  let T := bᵀ*b
  obtain ⟨σ,A,B,hab,ha,hc,hs,_⟩ := factorizacion_espectral_polar b
  have hi (i) : (1:ℝ)^2*(σ i)^2<1 := by
    have hx : σ i<1 := (hs i).2.trans_lt hg
    nlinarith only [(hs i).1,mul_pos (sub_pos.mpr hx) (show 0<1+σ i by linarith [(hs i).1])]
  obtain ⟨hpos,hroot⟩ := raiz_real T σ (raizEspectral_cuadrado b A B σ hab ha hc) 1 hi
  rw [raiz_real_producto σ 1 hi,Complex.ofReal_inj] at hroot
  simp only [one_pow,one_smul,one_mul] at hpos hroot
  change 0<(1-T).det ∧ (1-T).det≤1
  refine ⟨hpos,?_⟩
  have hq : Real.sqrt (1-T).det ≤ 1 := hroot ▸ prod_le_one (fun i _ => Real.sqrt_nonneg _)
    (fun i _ => (Real.sqrt_le_one).mpr (sub_le_self _ (sq_nonneg _)))
  nlinarith [Real.sq_sqrt hpos.le,Real.sqrt_nonneg (1-T).det]

theorem cola_ventana_clase {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (hD : D ∈ doublyStochastic ℝ (Fin K))
    {M γ : ℝ} (hγ : 0<γ) (hγ1 : γ≤1) (hK : 8≤(K:ℝ)*γ)
    (hm : ∀ i j, D i j≤M/K) (hg : ‖D-U K‖≤1-γ) :
    let C := cotaEspectralCola M γ
    mediaGamma K (fun t => if γ/4 < |(K:ℝ)/t-1| then |integrandoEstatico D t| else 0) ≤
      (48*Real.exp (C^2/(2*(γ^2/400)))/(γ^2/400)^2)/(K:ℝ)^2 := by
  have hn : 0<K := by
    by_contra! h
    have he : K=0 := by omega
    norm_num [he] at hK
  exact cola_estatica_de_F4 K D hγ hn (det_normal_en_unidad D (hg.trans_lt (by linarith))).2
    (F4_clase D hD hγ hγ1 (by simpa [mul_comm] using hK) hm hg)

end Erdos725.Articulo1
