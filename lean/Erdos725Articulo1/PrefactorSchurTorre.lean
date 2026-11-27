import Erdos725Articulo1.ModoSchurTorre
import Erdos725Articulo1.TrazaSchurTorre

open Finset Matrix
namespace Erdos725.Articulo1

noncomputable def inversaSchur {n : ℕ} (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (r c : Fin (n+1)) :=
  (complementoSchur D r c+mediaSignada n)⁻¹-mediaSignada n

noncomputable def cDosTorre (p : ℝ) := Real.log ((1-2*p)/(1-p)^2)

theorem factor_perturbacion_schur {n : ℕ} (hn : 0<n)
    (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (r c : Fin (n+1)) (Y : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit (bloqueMarcado D r c).det) (hG : (hessianoAjustado D).det≠0) :
    let P := complementoSchur D r c
    let W := P-operadorIncidencia Y
    (hessianoAjustado Y).det=(P+mediaSignada n).det*(1-inversaSchur D r c*W).det := by
  let P := complementoSchur D r c
  let Q := mediaSignada n
  let W := P-operadorIncidencia Y
  have h := determinante_schur_torre hn D r c hA
  have hS : (P+Q).det≠0 := by intro hh; rw [show (P+Q).det=0 from hh,mul_zero] at h; exact hG h
  have hPW : Q*W=0 := (proyector_schur_cero D r c hA Y).2.2.2
  have he : (P+Q)*(1-inversaSchur D r c*W)=hessianoAjustado Y := by
    change (P+Q)*(1-((P+Q)⁻¹-Q)*W)=_
    rw [sub_mul,hPW,sub_zero,mul_sub,mul_one,← Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS),one_mul]
    change P+Q-(P-operadorIncidencia Y)=operadorIncidencia Y+Q
    abel
  exact (congrArg Matrix.det he).symm.trans (Matrix.det_mul ..)

private theorem suma_marcada_schur {n : ℕ} (f : Fin (n+1) → Fin (n+1) → ℝ) (r c : Fin (n+1)) :
    sumaCeldas f=f r c+(∑ j, f r (c.succAbove j))+(∑ i, f (r.succAbove i) c)+
      sumaCeldas (fun i j => f (r.succAbove i) (c.succAbove j)) := by
  unfold sumaCeldas
  rw [Fin.sum_univ_succAbove (fun i => ∑ j, f i j) r,Fin.sum_univ_succAbove (f r) c]
  simp_rw [Fin.sum_univ_succAbove (fun j => f (r.succAbove _) j) c]
  rw [sum_add_distrib]; ring

/-- Diferencia exacta de la parte del predictor exterior a la entropía. Los tres primeros
términos c₂ abarcan todas las casillas retiradas con su multiplicidad uno
[parte_03.tex:66–85]. -/
theorem diferencia_prefactor_schur {n : ℕ} (hn : 0<n)
    (w p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (r c : Fin (n+1)) (q : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit (bloqueMarcado (p.map pesoTorre) r c).det)
    (hp : (hessianoAjustado (p.map pesoTorre)).det≠0) (hq : (hessianoAjustado (q.map pesoTorre)).det≠0) :
    let D := p.map pesoTorre
    let w' := w.submatrix r.succAbove c.succAbove
    let W := complementoSchur D r c-operadorIncidencia (q.map pesoTorre)
    (predictorTorre w' q-entropiaTorre w' q)-(predictorTorre w p-entropiaTorre w p)=
      Real.log (bloqueMarcado D r c).det/2+
      (cDosTorre (p r c)+(∑ j, cDosTorre (p r (c.succAbove j)))+(∑ i, cDosTorre (p (r.succAbove i) c)))/2-
      (sumaCeldas fun i j => cDosTorre (q i j)-cDosTorre (p (r.succAbove i) (c.succAbove j)))/2-
      Real.log (1-inversaSchur D r c*W).det/2 := by
  let D := p.map pesoTorre
  let Y := q.map pesoTorre
  let A := bloqueMarcado D r c
  let P := complementoSchur D r c
  let S := P+mediaSignada n
  let W := P-operadorIncidencia Y
  let F := 1-inversaSchur D r c*W
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hn1 : (0:ℝ)<n+1 := by positivity
  have hparent : (hessianoAjustado D).det=((n:ℝ)+1)/n*A.det*S.det := determinante_schur_torre hn D r c hA
  have hchild : (hessianoAjustado Y).det=S.det*F.det := factor_perturbacion_schur hn D r c Y hA hp
  have hSF : S.det*F.det≠0 := hchild ▸ hq
  obtain ⟨hSn,hFn⟩ := mul_ne_zero_iff.mp hSF
  have ha : A.det≠0 := isUnit_iff_ne_zero.mp hA
  have hLp := congrArg Real.log hparent
  have hLc := congrArg Real.log hchild
  rw [Real.log_mul (mul_ne_zero (div_ne_zero hn1.ne' hnR.ne') ha) hSn,Real.log_mul (div_ne_zero hn1.ne' hnR.ne') ha,
    Real.log_div hn1.ne' hnR.ne'] at hLp
  rw [Real.log_mul hSn hFn] at hLc
  have hnp := Real.log_mul (x:=4*Real.pi) (y:=(n:ℝ)+1) (by positivity) hn1.ne'
  have hnc := Real.log_mul (x:=4*Real.pi) (y:=(n:ℝ)) (by positivity) hnR.ne'
  have hrow := suma_marcada_schur (fun i j => cDosTorre (p i j)) r c
  dsimp only
  simp only [predictorTorre,Nat.cast_add,Nat.cast_one]
  change _-(sumaCeldas (fun i j => cDosTorre (q i j)))/2-Real.log (hessianoAjustado Y).det/2+_ -_-
    (_-(sumaCeldas (fun i j => cDosTorre (p i j)))/2-Real.log (hessianoAjustado D).det/2+_ -_)=
    Real.log A.det/2+_-(sumaCeldas _)/2-Real.log F.det/2
  rw [hLp,hLc,hnp,hnc,hrow]
  simp only [sumaCeldas,sum_sub_distrib]
  ring

end Erdos725.Articulo1

