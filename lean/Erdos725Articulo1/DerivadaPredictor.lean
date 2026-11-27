import Erdos725Articulo1.DerivadaAccion
import Erdos725Articulo1.DerivadaDetTorre

open Finset Matrix Filter
open scoped Topology
namespace Erdos725.Articulo1

private theorem simetria_green {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) (e f : Fin n × Fin n) :
    greenCasillas p e f=greenCasillas p f e := by
  let A := hessianoAjustado (p.map pesoTorre)
  have ha : Aᵀ=A := by
    ext i j
    cases i <;> cases j <;> simp [A,hessianoAjustado,masaBloque,mediaSignada,diagonal_apply,eq_comm,mul_comm]
    all_goals split <;> simp_all
  have hg : (greenTorre p)ᵀ=greenTorre p := by change A⁻¹ᵀ=A⁻¹; rw [transpose_nonsing_inv,ha]
  have h (i j : LineaT n) : greenTorre p i j=greenTorre p j i := congrFun (congrFun hg j) i
  dsimp only [greenCasillas]
  rw [h (.inl e.1) (.inl f.1),h (.inl e.1) (.inr f.2),h (.inr e.2) (.inl f.1),h (.inr e.2) (.inr f.2)]
  ring

private theorem contraccion_respuesta {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) (e : Fin n × Fin n)
    (f : Fin n → Fin n → ℝ) :
    (∑ i,∑ j, f i j*respuestaWard p (i,j) e) =
    pesoTorre (p e.1 e.2)*(f e.1 e.2-∑ i,∑ j, pesoTorre (p i j)*f i j*greenCasillas p e (i,j)) := by
  let τ := pesoTorre (p e.1 e.2)
  have H (i j : Fin n) : f i j*respuestaWard p (i,j) e =
      (if (i,j)=e then τ*f i j else 0)-τ*(pesoTorre (p i j)*f i j*greenCasillas p e (i,j)) := by
    unfold respuestaWard
    rw [simetria_green p (i,j) e]
    by_cases h : (i,j)=e <;> simp [h,τ] <;> ring
  simp only [H,sum_sub_distrib,← mul_sum]
  obtain ⟨r,c⟩:=e
  have he (i : Fin n) : (∑ j,if (i,j)=(r,c) then τ*f i j else 0)=if i=r then τ*f r c else 0 := by
    by_cases h : i=r <;> simp [Prod.mk.injEq,h]
  simp_rw [he]
  simp [τ,mul_sub]

private theorem local_log_deriv {p : ℝ} (hp : p≤1/8) :
    HasDerivAt (fun z : ℝ => Real.log ((1-2*z)/(1-z)^2)) (derivLogTorre p) p := by
  apply (derivadas_insercion hp).2.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (by linarith : p<1/2)] with t ht
  rw [Real.log_div (by linarith) (pow_ne_zero _ (by linarith)),Real.log_pow]
  norm_num

theorem derivada_predictor_por_Ward {n : ℕ} (w p : Matrix (Fin n) (Fin n) ℝ) (e : Fin n × Fin n)
    (hp : PuntoTorre w p) (hs : ∀ i j,p i j≤1/8) (hd : IsUnit (hessianoAjustado (p.map pesoTorre)).det)
    (q : ℝ → Matrix (Fin n) (Fin n) ℝ) (h0 : q 0=p)
    (hq : ∀ i j, HasDerivAt (fun t => q t i j) (respuestaWard p (i,j) e) 0)
    (hz : ∀ i j,p i j=0 → ∀ t,q t i j=0) :
    HasDerivAt (fun t : ℝ => predictorTorre
      (Matrix.of fun i j => w i j*Real.exp (t*(if (i,j)=e then 1 else 0))) (q t))
      (p e.1 e.2*(1+correccionWard p e)) 0 := by
  have ha := derivada_entropia_torre w p e hp hd q h0 hq hz
  have hlog := derivada_normalizador_torre p e hs hd q h0 hq
  let R (i j : Fin n) := respuestaWard p (i,j) e
  have hc (i j : Fin n) : HasDerivAt (fun t : ℝ => Real.log ((1-2*q t i j)/(1-q t i j)^2))
      (derivLogTorre (p i j)*R i j) 0 := by
    have he := local_log_deriv (hs i j)
    rw [← show q 0 i j=p i j by rw [h0]] at he
    simpa only [h0,R] using he.comp (0:ℝ) (hq i j)
  have hcell := HasDerivAt.sum (u:=univ) (fun i _ => HasDerivAt.sum (u:=univ) (fun j _ => hc i j))
  have hh := (((ha.sub (hcell.div_const 2)).sub (hlog.div_const 2)).add_const (Real.log (4*Real.pi*n)/2))
  convert hh using 1
  · ext t
    simp [predictorTorre,sumaCeldas,Finset.sum_apply]
  · let E (i j : Fin n) := errorWard p (i,j)
    have hsum : (∑ i,∑ j,(derivLogTorre (p i j)*R i j))+
        (∑ i,∑ j,(derivPesoTorre (p i j)*R i j)*greenCasillas p (i,j) (i,j)) =
        ∑ i,∑ j,E i j*R i j := by
      have hzero : ∑ i,∑ j,R i j=0 := by simp [R,(ward_respuesta_cero p hd e).1]
      dsimp only [E,errorWard]
      simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,← mul_sum,hzero,mul_zero,sub_zero]
      congr 1
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    have he := contraccion_respuesta p e E
    change (∑ i,∑ j,E i j*R i j)=_ at he
    unfold correccionWard
    change _=p e.1 e.2-_/2-_/2
    rw [show ∀ a b c : ℝ,a-b/2-c/2=a-(b+c)/2 by intros;ring,hsum,he]
    dsimp only [E,pesoTorre]
    have hne : 1-2*p e.1 e.2≠0 := by linarith [hs e.1 e.2]
    field_simp [hne]
    ring

end Erdos725.Articulo1
