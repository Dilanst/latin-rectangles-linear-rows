import Erdos725Articulo1.TorreClase
import Erdos725Articulo1.NormalizacionMenor
import Erdos725Articulo1.IdentidadTorre

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

noncomputable def entropiaTorre {n : ℕ} (w p : Matrix (Fin n) (Fin n) ℝ) :=
  sumaCeldas fun i j => -(p i j)*Real.log (p i j/w i j)+(1-p i j)*Real.log (1-p i j)

/-- Predictor de torres usando el determinante ajustado para retirar el modo nulo
[ap_punto.tex:5–13; ap_delta.tex:25–33]. -/
noncomputable def predictorTorre {n : ℕ} (w p : Matrix (Fin n) (Fin n) ℝ) :=
  entropiaTorre w p-(sumaCeldas fun i j => Real.log ((1-2*p i j)/(1-p i j)^2))/2-
    Real.log (hessianoAjustado (p.map pesoTorre)).det/2+Real.log (4*Real.pi*n)/2

noncomputable def errorTorre {n : ℕ} (w p : Matrix (Fin n) (Fin n) ℝ) :=
  Real.log w.permanent-predictorTorre w p

noncomputable def omegaTorre (x : ℝ) := Real.log (1-2*x)/2-2*Real.log (1-x)-x

noncomputable def restoStirlingTorre (n : ℕ) :=
  Real.log (normalizadorOrden n)+n-Real.log (2*Real.pi*n)/2-1/(12*n)

theorem masa_potenciales {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D∈doublyStochastic ℝ (Fin n))
    (x y : Fin n → ℝ) : sumaCeldas (fun i j => D i j*(x i+y j))=(∑ i, x i)+(∑ j, y j) := by
  obtain ⟨_,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
  simp only [sumaCeldas,mul_add,sum_add_distrib]
  rw [sum_comm (f:=fun i j => D i j*y j)]
  simp only [← sum_mul,hr,hc,one_mul]

private theorem entropia_casilla {p w s : ℝ} (hp : 0≤p) (hs : p<1/2) (he : p*(1-p)=w*Real.exp s) :
    -p*Real.log (p/w)+(1-p)*Real.log (1-p)=Real.log (1-p)-p*s := by
  rcases hp.eq_or_lt with h|h
  · simp [←h]
  have h1 : 0<1-p := by linarith
  have hw : 0<w := pos_of_mul_pos_left (he ▸ mul_pos h h1) (Real.exp_pos s).le
  have hh := congrArg Real.log he
  rw [Real.log_mul h.ne' h1.ne',Real.log_mul hw.ne' (Real.exp_pos s).ne',Real.log_exp] at hh
  rw [Real.log_div h.ne' hw.ne']
  nlinarith only [congrArg (fun a : ℝ => a*p) hh]

theorem entropia_punto_torre {n : ℕ} (w p : Matrix (Fin n) (Fin n) ℝ)
    (hp : p∈doublyStochastic ℝ (Fin n)) (hs : ∀ i j, p i j<1/2)
    (z y : Fin n → ℝ) (he : ∀ i j, p i j*(1-p i j)=w i j*Real.exp (z i+y j)) :
    entropiaTorre w p=sumaCeldas (fun i j => Real.log (1-p i j))-((∑ i, z i)+(∑ j, y j)) := by
  rw [← masa_potenciales hp z y]
  simp only [entropiaTorre,sumaCeldas,entropia_casilla (nonneg_of_mem_doublyStochastic hp) (hs _ _) (he _ _),sum_sub_distrib]

private theorem total_biestocastico {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D∈doublyStochastic ℝ (Fin n)) :
    sumaCeldas D=n := by simp [sumaCeldas,(mem_doublyStochastic_iff_sum.mp hD).2.1]

theorem identidad_delta_exacta {n : ℕ} (hn : 0<n) (D p : Matrix (Fin n) (Fin n) ℝ)
    (hD : D∈doublyStochastic ℝ (Fin n)) (hr : ‖D-U n‖<1)
    (hp : p∈doublyStochastic ℝ (Fin n)) (hs : ∀ i j, p i j<1/2)
    (z y : Fin n → ℝ) (he : ∀ i j, p i j*(1-p i j)=D i j*Real.exp (z i+y j))
    (hT : (hessianoAjustado (p.map pesoTorre)).det≠0) :
    let S := hessianoAjustado D
    let E := hessianoAjustado (p.map pesoTorre)-S
    errorTorre D p-calE D =
      -(sumaCeldas fun i j => p i j-D i j-D i j*(z i+y j))+
      (sumaCeldas fun i j => omegaTorre (p i j))+Real.log (1+S⁻¹*E).det/2+
      1/(12*n)+restoStirlingTorre n := by
  let b := D-U n
  let S := hessianoAjustado D
  let T := hessianoAjustado (p.map pesoTorre)
  let L := (∑ i, z i)+(∑ j, y j)
  have hvar : -(sumaCeldas fun i j => p i j-D i j-D i j*(z i+y j))=L := by
    simp only [sumaCeldas,sum_sub_distrib]
    change -(sumaCeldas p-sumaCeldas D-sumaCeldas (fun i j => D i j*(z i+y j)))=L
    rw [total_biestocastico hp,total_biestocastico hD,masa_potenciales hD z y]
    dsimp [L]; ring
  let c (i j : Fin n) := Real.log ((1-2*p i j)/(1-p i j)^2)
  have hloc (i j : Fin n) : c i j=2*(omegaTorre (p i j)+p i j+Real.log (1-p i j)) := by
    have ha : 0<1-2*p i j := by linarith [hs i j]
    have hb : 0<1-p i j := by linarith [hs i j]
    dsimp [c,omegaTorre]
    rw [Real.log_div ha.ne' (pow_pos hb _).ne',Real.log_pow]
    ring
  have hsumc : sumaCeldas c=2*((sumaCeldas fun i j => omegaTorre (p i j))+n+
      (sumaCeldas fun i j => Real.log (1-p i j))) := by
    simp only [sumaCeldas,hloc,← mul_sum,sum_add_distrib]
    rw [show (∑ i, ∑ j, p i j)=(n:ℝ) from total_biestocastico hp]
  have hg := det_uno_menos_gram_pos b hr
  have hS : S.det=2*(1-bᵀ*b).det := det_hessiano_ajustado hn hD
  have hSn : S.det≠0 := by rw [hS]; positivity
  have hdet : (1+S⁻¹*(T-S)).det=T.det/S.det := by
    have hinv := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hSn)
    rw [mul_sub,hinv,add_sub_cancel,Matrix.det_mul,Matrix.det_nonsing_inv,div_eq_inv_mul]
    simp
  have hlogdet : Real.log (1+S⁻¹*(T-S)).det=Real.log T.det-Real.log 2-Real.log (1-bᵀ*b).det := by
    rw [hdet,Real.log_div hT hSn,hS,Real.log_mul (by norm_num) hg.ne']; ring
  have hpi : Real.log (4*Real.pi*n)=Real.log 2+Real.log (2*Real.pi*n) := by
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn
    rw [← Real.log_mul (by norm_num) (by positivity)]
    ring_nf
  have hL : Real.log D.permanent=Real.log (normalizadorOrden n)-Real.log (1-bᵀ*b).det/2+calE D :=
    log_permanente_estatico hn hD
  dsimp only
  rw [errorTorre,predictorTorre,entropia_punto_torre D p hp hs z y he,hvar,hL,hpi]
  change _-((sumaCeldas (fun i j => Real.log (1-p i j))-L)-sumaCeldas c/2-Real.log T.det/2+
    (Real.log 2+Real.log (2*Real.pi*n))/2)-_ = L+_+Real.log (1+S⁻¹*(T-S)).det/2+_+_
  rw [hsumc,hlogdet,restoStirlingTorre]
  ring

/-- La brecha de la forma ajustada implica positividad del determinante que figura en el predictor. -/
theorem det_hessiano_pos_de_brecha {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) {a : ℝ} (ha : 0<a)
    (hg : ∀ z, a*(∑ i, z i^2) ≤ formaLineas (hessianoAjustado w) z) : 0<(hessianoAjustado w).det := by
  apply Matrix.PosDef.det_pos
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · change (hessianoAjustado w)ᴴ=hessianoAjustado w
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    have hs : (masaBloque w)ᵀ=masaBloque w := by ext u v; cases u <;> cases v <;> rfl
    have hm : (mediaSignada n)ᵀ=mediaSignada n := by ext u v; simp [mediaSignada,mul_comm]
    simp only [hessianoAjustado,transpose_add,diagonal_transpose,hs,hm]
  · intro x hx
    have hn : ∃ i, x i≠0 := by by_contra! h; exact hx (funext h)
    obtain ⟨i,hi⟩ := hn
    have hsum : 0<∑ j, x j^2 := sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
    have he : x ⬝ᵥ ((hessianoAjustado w) *ᵥ x)=formaLineas (hessianoAjustado w) x := by
      simp only [formaLineas,dotProduct,mulVec,mul_sum,mul_assoc]
    simpa only [star_trivial,he] using (mul_pos ha hsum).trans_le (hg x)

/-- El logaritmo del predictor cambia por la suma de los potenciales al reescalar los pesos.
Por consiguiente el error del predictor es invariante [ap_identidad.tex:80–85]. -/
theorem invariancia_error_torre {n : ℕ} (D w p : Matrix (Fin n) (Fin n) ℝ) (z y : Fin n → ℝ)
    (hD : D∈doublyStochastic ℝ (Fin n)) (hp : PuntoTorre D p)
    (hsc : ∀ i j, D i j=w i j*Real.exp (z i+y j)) :
    errorTorre D p=errorTorre w p := by
  let L := (∑ i, z i)+(∑ j, y j)
  have he : escalarMenor w (Function.Embedding.refl _) (Function.Embedding.refl _) z y=D := by
    ext i j; rw [hsc]; simp [escalarMenor,Real.exp_add,mul_left_comm,mul_assoc]
  have hper : D.permanent=Real.exp L*w.permanent := by
    rw [← he,permanente_escala_menor]; rfl
  have hwp := pos_of_mul_pos_right (hper ▸ permanente_biestocastico_pos hD) (Real.exp_pos L).le
  obtain ⟨hp,hs,u,v,hep⟩ := hp
  have hew (i j : Fin n) : p i j*(1-p i j)=w i j*Real.exp ((z i+u i)+(y j+v j)) := by
    rw [hep,hsc,mul_assoc,← Real.exp_add]; ring_nf
  have hE := entropia_punto_torre D p hp hs u v hep
  have hF := entropia_punto_torre w p hp hs (fun i => z i+u i) (fun j => y j+v j) hew
  rw [errorTorre,errorTorre,hper,Real.log_mul (Real.exp_pos _).ne' hwp.ne',Real.log_exp]
  simp only [predictorTorre,hE,hF,L,sum_add_distrib]
  ring

end Erdos725.Articulo1

