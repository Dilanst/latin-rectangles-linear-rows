import Erdos725Articulo1.AccionCuadratica

open Finset Matrix
namespace Erdos725.Articulo1

private theorem identidad_dual_escalar {x y w a b : ℝ} (hx : 0≤x) (_hy : 0≤y)
    (hsx : x<1/2) (hsy : y<1/2) (ha : x*(1-x)=w*Real.exp a) (hb : y*(1-y)=w*Real.exp b) :
    Real.log (1-x)+2*x-(Real.log (1-y)+2*y)-y*(a-b)=valorDualRel x y := by
  have hx1 : 0<1-x := by linarith
  have hy1 : 0<1-y := by linarith
  rcases hx.eq_or_lt with h|h
  · have hw : w=0 := by simpa [← h] using ha.symm
    have hy0 := (mul_eq_zero.mp (by simpa [hw] using hb)).resolve_right hy1.ne'
    simp [valorDualRel,← h,hy0]
  · have hw : 0<w := pos_of_mul_pos_left (ha ▸ mul_pos h hx1) (Real.exp_pos _).le
    have hh : 0<y := pos_of_mul_pos_left (hb.symm ▸ mul_pos hw (Real.exp_pos _)) hy1.le
    have hs := congrArg Real.log ha
    have ht := congrArg Real.log hb
    rw [Real.log_mul h.ne' hx1.ne',Real.log_mul hw.ne' (Real.exp_pos _).ne',Real.log_exp] at hs
    rw [Real.log_mul hh.ne' hy1.ne',Real.log_mul hw.ne' (Real.exp_pos _).ne',Real.log_exp] at ht
    unfold valorDualRel
    rw [Real.log_div hh.ne' h.ne',Real.log_div hy1.ne' hx1.ne']
    linear_combination y*(hs-ht)

/-- Expresión exacta de la pérdida de acción en función de las dos matrices físicas. -/
theorem diferencia_dual_por_casillas {n : ℕ} (w p q : Matrix (Fin n) (Fin n) ℝ)
    (hp : ∀ i j,0≤p i j) (hs : ∀ i j,p i j<1/2) (hq : q∈doublyStochastic ℝ (Fin n))
    (hl : ∀ i j,q i j<1/2) (a b a' b' : Fin n→ℝ)
    (hw : ∀ i j,p i j*(1-p i j)=w i j*Real.exp (a i+b j))
    (hw' : ∀ i j,q i j*(1-q i j)=w i j*Real.exp (a' i+b' j)) :
    accionDualTorre p a b-accionDualTorre q a' b'=sumaCeldas (fun i j => valorDualRel (p i j) (q i j)) := by
  have hh (i j : Fin n) := identidad_dual_escalar (hp i j) (nonneg_of_mem_doublyStochastic hq) (hs i j)
    (hl i j) (hw i j) (hw' i j)
  have hm := masa_potenciales hq (fun i => a i-a' i) (fun j => b j-b' j)
  simp only [sumaCeldas,sum_sub_distrib] at hm
  have he (i j : Fin n) : (a i+b j)-(a' i+b' j)=(a i-a' i)+(b j-b' j) := by ring
  simp only [accionDualTorre,sumaCeldas,← hh,he,sum_add_distrib,sum_sub_distrib]
  linarith only [hm]

/-- El término de segundo orden de la pérdida dual es una contracción lineal del Green
con la diferencia de las dos matrices. La cota es por unidad de masa. -/
theorem resto_accion_por_masa {p q g a t z : ℝ} (hp : 0≤p) (hpa : p≤a) (ha : a≤1/8)
    (ht : 0≤t) (ht' : t≤1/2) (habs : |q-p|≤p*t) (hlin : |q-p*(1-g)|≤p*z) :
    |valorDualRel p q-(p-q)*g/2|≤p*(8*t^3+a*t^2+t*z/2) := by
  obtain hp0|hp0 := hp.eq_or_lt
  · have hq : q=0 := by rw [← hp0,sub_zero,zero_mul,abs_nonpos_iff] at habs; exact habs
    simp [valorDualRel,← hp0,hq]
  · have h0 := resto_dual_casilla hp hpa ha ht ht' habs
    have h1 : (q-p)^2/(2*p)-(p-q)*g/2 = ((q-p)/p)*(q-p*(1-g))/2 := by field_simp [hp0.ne'];ring
    have hr : |(q-p)/p|≤t := by rw [abs_div,abs_of_pos hp0,div_le_iff₀ hp0];linarith only [habs]
    have he := abs_sub_le (valorDualRel p q) ((q-p)^2/(2*p)) ((p-q)*g/2)
    rw [h1,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
    nlinarith only [he,h0,mul_le_mul hr hlin (abs_nonneg _) ht]

end Erdos725.Articulo1
