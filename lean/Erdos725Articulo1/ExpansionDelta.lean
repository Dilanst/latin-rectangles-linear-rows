import Erdos725Articulo1.SumaDelta
import Erdos725Articulo1.StirlingPreciso

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Constante de A.9 para B que controla entradas y potenciales, y A,H que controlan
las entradas y las filas absolutas del inverso. -/
noncomputable def constanteDelta (B A H : ℝ) :=
  let V := 65014*B^2
  let U := 2070*B^3
  let J := 65011*B^3
  let R := 2*H*U
  let C := 75000*B^4+J*(4*A)/2+B*R*(B+(B+R)+4*A)/2
  1+C+(32*(H*V)^3+(2+8*A+8*A^2)*V^2)/2+2*(U+J)*(V+B^2)/4

theorem expansion_delta_con_punto {n : ℕ} (hn : 0<n) (D p : Matrix (Fin n) (Fin n) ℝ)
    (hD : D∈doublyStochastic ℝ (Fin n)) (hr : ‖D-U n‖<1)
    (hp : p∈doublyStochastic ℝ (Fin n)) (hsmall : ∀ i j, p i j<1/2) (x y : Fin n → ℝ)
    (hstat : ∀ i j, p i j*(1-p i j)=D i j*Real.exp (x i+y j))
    (hT : (hessianoAjustado (p.map pesoTorre)).det≠0)
    {B A H : ℝ} (hB : 0≤B) (hA : 0≤A) (hH : 0≤H)
    (hentr : ∀ i j, D i j≤B/n) (hs : ∀ i j, |x i+y j|≤B/n) (he : B/n≤1/32)
    (hG : ∀ i j, |((hessianoAjustado D)⁻¹-1) i j|≤A/n)
    (hGr : ∀ i, ∑ j, |(hessianoAjustado D)⁻¹ i j|≤H) (hsize : 4*H*(65014*B^2)≤n) :
    |errorTorre D p-calE D-deltaIncidencia D/n|≤constanteDelta B A H/(n:ℝ)^2 := by
  let G := (hessianoAjustado D)⁻¹
  let s := fun i j => x i+y j
  let σ := aditivoTorre (potencialLinealTorre D)
  let d := p.map pesoTorre-D
  let v := fun i j => p i j-D i j-D i j*s i j
  let h := fun i j => valorIncidencia G i j-2
  let V := 65014*B^2
  let T := 2070*B^3
  let J := 65011*B^3
  let R := 2*H*T
  let C := 75000*B^4+J*(4*A)/2+B*R*(B+(B+R)+4*A)/2
  let Cdet := 32*(H*V)^3+(2+8*A+8*A^2)*V^2
  let Cdiag := 2*(T+J)*(V+B^2)
  let E := cambioHessiano d
  let F := fun i j => terminoIncidencia (D i j) (σ i j) (h i j)
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hd0 : ∀ i j, 0≤D i j := fun _ _ => nonneg_of_mem_doublyStochastic hD
  have cell (i j : Fin n) := cancelacion_casilla_delta (hd0 i j) (hentr i j) (hs i j) he
    (nonneg_of_mem_doublyStochastic hp) (hsmall i j) (hstat i j)
  have hv (i j : Fin n) : |v i j-D i j^2|≤T/(n:ℝ)^3 := (cell i j).2.1.trans_eq (by dsimp [T]; ring)
  have hj (i j : Fin n) : |d i j-(D i j*s i j+2*D i j^2)|≤J/(n:ℝ)^3 :=
    (cell i j).2.2.1.trans_eq (by dsimp [J]; ring)
  have hd (i j : Fin n) : |d i j|≤V/(n:ℝ)^2 := (cell i j).2.2.2.trans_eq (by dsimp [V]; ring)
  have hq (i j : Fin n) : |D i j^2|≤B^2/(n:ℝ)^2 := by
    rw [abs_of_nonneg (sq_nonneg _),← div_pow]
    exact pow_le_pow_left₀ (hd0 _ _) (hentr i j) 2
  have hdiff (i j : Fin n) : |s i j-σ i j|≤R/(n:ℝ)^2 := by
    have hh := aproximacion_potencial_lineal hn hD hp hr x y
      (by dsimp [T]; positivity : 0≤T/(n:ℝ)^3) hH hGr hv i j
    exact hh.trans_eq (by dsimp [R]; field_simp)
  have hσ (i j : Fin n) : |σ i j|≤(B+R)/n := by
    have hr0 : 0≤R := by dsimp [R,T]; positivity
    have hi : R/(n:ℝ)^2 ≤ R/n := div_le_div_of_nonneg_left hr0 hnR (by nlinarith [mul_le_mul_of_nonneg_left hn1 hnR.le])
    have hab := abs_sub (s i j) (s i j-σ i j)
    rw [sub_sub_cancel] at hab
    exact hab.trans ((add_le_add (hs i j) ((hdiff i j).trans hi)).trans_eq (by ring))
  have hI (i j : Fin n) : |h i j|≤4*A/n := (incidencia_menos_dos G hG i j).trans_eq (by ring)
  have hc (i j : Fin n) :
      |(-2*v i j+omegaTorre (p i j)+d i j-D i j*s i j+d i j*h i j/2)-F i j|≤C/(n:ℝ)^4 := by
    apply (resto_final_casilla_delta ((abs_of_nonneg (hd0 i j)).le.trans (hentr i j))
      (hs i j) (hσ i j) (hdiff i j) (hI i j) (cell i j).1 (hj i j)).trans_eq
    dsimp [C]; ring
  have hC := suma_celdas_cota _ hc
  rw [show (n:ℝ)^2*(C/(n:ℝ)^4)=C/(n:ℝ)^2 by field_simp] at hC
  have hdiag : |(∑ a, (E a a)^2)-∑ a,(masaCuadradaLinea D a)^2|≤Cdiag/(n:ℝ)^2 :=
    cuadrados_masas_delta hn D p hD hp s d (by dsimp [T]; positivity) (by dsimp [J]; positivity) hd hq hv hj
  have hGc (j : Fin n ⊕ Fin n) : ∑ i, |G i j|≤H := by
    have hsym (i : Fin n ⊕ Fin n) : G i j=G j i := congrArg (fun A : Matrix _ _ ℝ => A j i) (simetria_inversa_hessiano D)
    simpa only [hsym] using hGr j
  have hdet : |Real.log (1+G*E).det-(∑ i, ∑ j, d i j*valorIncidencia G i j)+(∑ a, (E a a)^2)/2|≤Cdet/(n:ℝ)^2 :=
    expansion_det_hessiano hn G d hA hH (by dsimp [V]; positivity) (norma_por_filas_columnas G hH hGr hGc) hG hd hsize
  have hmass : sumaCeldas v+sumaCeldas (fun i j => D i j*s i j)=0 := by
    have hh := sum_congr (s₁:=univ) rfl (fun i _ => masa_linea_margen hD hp s (.inl i))
    simpa [masaPorLinea,sumaCeldas,v,sum_add_distrib] using hh
  have hcEq : sumaCeldas (fun i j => (-2*v i j+omegaTorre (p i j)+d i j-D i j*s i j+d i j*h i j/2)-F i j) =
      -sumaCeldas v+sumaCeldas (fun i j => omegaTorre (p i j))+(∑ i, ∑ j, d i j*valorIncidencia G i j)/2-sumaCeldas F := by
    have hl (i j : Fin n) : d i j*h i j/2=d i j*valorIncidencia G i j/2-d i j := by dsimp [h]; ring
    simp only [sumaCeldas,hl,sum_sub_distrib,sum_add_distrib,← sum_div,← mul_sum] at hmass ⊢
    linarith only [hmass]
  rw [hcEq] at hC
  have hgreen (i j : Fin n) : greenEnCasilla D i j-2=h i j := by dsimp [greenEnCasilla,h,valorIncidencia,G]; ring
  have hdelt : deltaIncidencia D/n=1/(12*n)+sumaCeldas F-(∑ a,(masaCuadradaLinea D a)^2)/4 := by
    simp only [deltaIncidencia,hgreen]
    change (1/12+(n:ℝ)*(sumaCeldas F-(∑ a,(masaCuadradaLinea D a)^2)/4))/n=_
    field_simp; ring
  have heq := identidad_delta_exacta hn D p hD hr hp hsmall x y hstat hT
  dsimp only at heq
  rw [cambio_hessiano_resta] at heq
  change errorTorre D p-calE D= -sumaCeldas v+sumaCeldas (fun i j => omegaTorre (p i j))+
    Real.log (1+G*E).det/2+1/(12*n)+restoStirlingTorre n at heq
  obtain ⟨hlo,hup⟩ := resto_stirling_torre hn
  have hη : -(1/(n:ℝ)^2)≤restoStirlingTorre n := le_trans (neg_le_neg ((one_div_le_one_div_of_le
    (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left hn1 (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ)]) :
      1/(360*(n:ℝ)^3)≤1/(n:ℝ)^2))) hlo
  rw [hdelt,heq]
  change _ ≤ (1+C+Cdet/2+Cdiag/4)/(n:ℝ)^2
  rw [show (1+C+Cdet/2+Cdiag/4)/(n:ℝ)^2=1/(n:ℝ)^2+C/(n:ℝ)^2+(Cdet/(n:ℝ)^2)/2+(Cdiag/(n:ℝ)^2)/4 by ring]
  apply abs_le.mpr
  constructor <;> linarith only [hη,hup,(abs_le.mp hC).1,(abs_le.mp hC).2,(abs_le.mp hdet).1,
    (abs_le.mp hdet).2,(abs_le.mp hdiag).1,(abs_le.mp hdiag).2,show 0≤1/(n:ℝ)^2 by positivity]

end Erdos725.Articulo1

