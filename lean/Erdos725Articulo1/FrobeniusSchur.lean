import Erdos725Articulo1.CotaCorreccionSchur
import Erdos725Articulo1.LogdetFrobenius
import Erdos725Articulo1.HessianoMenor

open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo1

noncomputable def perturbacionSchur {k : ℕ} (p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (e : Fin (k+1) × Fin (k+1)) (q : Matrix (Fin k) (Fin k) ℝ) :=
  complementoSchur (p.map pesoTorre) e.1 e.2-operadorIncidencia (q.map pesoTorre)

theorem entrada_perturbacion_schur {k : ℕ} (hk : 0<k)
    (p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (q : Matrix (Fin k) (Fin k) ℝ) (e : Fin (k+1) × Fin (k+1))
    (hp : p∈doublyStochastic ℝ (Fin (k+1))) (hq : q∈doublyStochastic ℝ (Fin k))
    {u t : ℝ} (hu : u≤1/16) (ht : 0≤t) (ht1 : t≤1) (hm : ∀ i j, p i j≤u)
    (hcl : ∀ i j, |q i j-p (e.1.succAbove i) (e.2.succAbove j)|≤t*p (e.1.succAbove i) (e.2.succAbove j))
    (a b : LineaT k) : |perturbacionSchur p e q a b|≤10*u*t+34*u^2+2/((k+1:ℕ):ℝ)^2 := by
  let D := p.map pesoTorre
  let Y := q.map pesoTorre
  let i := indiceRetenido e.1 e.2
  have hH := hessiano_menor_entrada hk p q e hp hq hu ht ht1 hm hcl a b
  change |hessianoAjustado Y a b-hessianoAjustado D (i a) (i b)|≤_ at hH
  have hP : |mediaSignada k a b-mediaSignada (k+1) (i a) (i b)|≤1/((k+1:ℕ):ℝ)^2 := by
    have hs (v : LineaT k) : signoLinea (i v)=signoLinea v := by cases v <;> rfl
    have hab (v : LineaT k) : |signoLinea v|=1 := by cases v <;> norm_num [signoLinea]
    have hkR : 0<(k:ℝ) := by exact_mod_cast hk
    have hk1 : 1≤(k:ℝ) := by exact_mod_cast hk
    change |signoLinea a*signoLinea b/(2*k)-signoLinea (i a)*signoLinea (i b)/(2*↑(k+1:ℕ))|≤_
    rw [hs,hs]; push_cast
    rw [show signoLinea a*signoLinea b/(2*k)-signoLinea a*signoLinea b/(2*((k:ℝ)+1))=
      signoLinea a*signoLinea b*(1/(2*k*(k+1))) by field_simp; ring,abs_mul,abs_mul,hab,hab]
    simp only [one_mul,abs_of_pos (by positivity : 0<(1:ℝ)/(2*k*(k+1)))]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [mul_nonneg (by linarith : 0≤(k:ℝ)-1) (by positivity : 0≤(k:ℝ)+1)]
  have hQ := cota_correccion_schur p hp e.1 e.2 hu hm a b
  have he : perturbacionSchur p e q a b =
      -((hessianoAjustado Y a b-hessianoAjustado D (i a) (i b))-
        (mediaSignada k a b-mediaSignada (k+1) (i a) (i b)))-
      correccionSchur D e.1 e.2 a b := by
    change (operadorIncidencia D (i a) (i b)-correccionSchur D e.1 e.2 a b)-operadorIncidencia Y a b=_
    change _ = -(((operadorIncidencia Y a b+_)-(operadorIncidencia D (i a) (i b)+_))-_)-_
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_neg]
  apply ((add_le_add ((abs_sub _ _).trans (add_le_add hH hP)) hQ)).trans_eq
  ring

/-- Energía de Frobenius y norma del cambio de Schur para el punto físico q.
La constante depende de las cotas de entrada y de estabilidad relativa. -/
theorem frobenius_perturbacion_schur {k : ℕ} (hk : 0<k)
    (p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (q : Matrix (Fin k) (Fin k) ℝ) (e : Fin (k+1) × Fin (k+1))
    (hp : p∈doublyStochastic ℝ (Fin (k+1))) (hq : q∈doublyStochastic ℝ (Fin k))
    {C T : ℝ} (hC : 0≤C) (hT : 0≤T) (hsmall : 16*C≤(k+1:ℕ)) (ht : T≤(k+1:ℕ))
    (hm : ∀ i j, p i j≤C/(k+1:ℕ))
    (hcl : ∀ i j, |q i j-p (e.1.succAbove i) (e.2.succAbove j)|≤(T/(k+1:ℕ))*p (e.1.succAbove i) (e.2.succAbove j)) :
    let L := 10*C*T+34*C^2+2
    let W := perturbacionSchur p e q
    energiaFrobenius W≤4*L^2/((k+1:ℕ):ℝ)^2 ∧ ‖W‖≤2*L/(k+1:ℕ) := by
  let N : ℝ := (k+1:ℕ)
  let L := 10*C*T+34*C^2+2
  let W := perturbacionSchur p e q
  have hN : 0<N := by dsimp [N]; positivity
  have hL : 0≤L := by dsimp [L]; positivity
  have hkN : (k:ℝ)≤N := by dsimp [N]; push_cast; linarith
  have he (i j : LineaT k) : |W i j|≤L/N^2 := by
    refine (entrada_perturbacion_schur hk p q e hp hq (u:=C/N) ((div_le_iff₀ hN).mpr (by linarith only [hsmall]))
      (div_nonneg hT hN.le) ((div_le_one hN).mpr ht) hm hcl i j).trans_eq ?_
    dsimp only [L,N]; ring
  have hR (v : LineaT k → ℝ) (hv : ∀ j, |v j|≤L/N^2) : (∑ j,|v j|)≤2*L/N := by
    calc
      _ ≤ ∑ _j : LineaT k, L/N^2 := sum_le_sum fun j _ => hv j
      _ = (2*(k:ℝ))*(L/N^2) := by simp only [sum_const,card_univ,Fintype.card_sum,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]; ring
      _ ≤ (2*N)*(L/N^2) := by gcongr
      _ = _ := by field_simp
  constructor
  · change energiaFrobenius W≤4*L^2/N^2
    have hsq (i j : LineaT k) : W i j^2≤(L/N^2)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he i j) 2
    calc
      _ ≤ ∑ _i : LineaT k, ∑ _j : LineaT k, (L/N^2)^2 := sum_le_sum fun i _ => sum_le_sum fun j _ => hsq i j
      _ = (2*(k:ℝ))^2*(L/N^2)^2 := by simp only [sum_const,card_univ,Fintype.card_sum,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]; ring
      _ ≤ (2*N)^2*(L/N^2)^2 := by gcongr
      _ = _ := by field_simp; ring
  · exact norma_por_filas_columnas W (by positivity) (fun i => hR (W i) (he i))
      (fun j => hR (fun i => W i j) (fun i => he i j))

end Erdos725.Articulo1

