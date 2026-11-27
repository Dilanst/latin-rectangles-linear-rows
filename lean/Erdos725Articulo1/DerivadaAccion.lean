import Erdos725Articulo1.RamaPeso
import Erdos725Articulo1.AccionInsercion

open Matrix Finset Filter
open scoped Topology
namespace Erdos725.Articulo1

private theorem entropia_marcada_escalar {p w a h u : ℝ} {q : ℝ → ℝ}
    (hp : 0<p) (hl : p<1/2) (hs : p*(1-p)=w*Real.exp u) (hc : q 0=p)
    (hq : HasDerivAt q h 0) :
    HasDerivAt (fun t : ℝ => -(q t)*Real.log (q t/(w*Real.exp (t*a)))+(1-q t)*Real.log (1-q t))
      (p*a-(2+u)*h) 0 := by
  have hw : 0<w := by
    have hh : 0<w*Real.exp u := hs ▸ mul_pos hp (by linarith)
    exact pos_of_mul_pos_left hh (Real.exp_pos _).le
  have hlog : Real.log (p/w)+Real.log (1-p)=u := by
    rw [← Real.log_mul (div_ne_zero hp.ne' hw.ne') (by linarith)]
    rw [show p/w*(1-p)=Real.exp u by rw [div_mul_eq_mul_div,hs]; field_simp, Real.log_exp]
  have hd := (hasDerivAt_id (0:ℝ)).mul_const a
  have he := hd.exp.const_mul w
  have hw0 : w*Real.exp (id (0:ℝ)*a)≠0 := mul_ne_zero hw.ne' (Real.exp_ne_zero _)
  have hdq := hq.div he hw0
  have hlogq := hdq.log (by simp [hc,hp.ne',hw.ne'])
  have hv := (hq.const_sub 1).log (by rw [hc]; linarith)
  have hh := (hq.neg.mul hlogq).add ((hq.const_sub 1).mul hv)
  convert hh using 1
  rw [← hlog]
  simp [hc]
  field_simp [hp.ne',hw.ne',show 1-p≠0 by linarith]
  ring

/-- Derivada de la entropía del tablero con respecto al peso marcado. -/
theorem derivada_entropia_torre {n : ℕ} (w p : Matrix (Fin n) (Fin n) ℝ) (e : Fin n × Fin n)
    (hp : PuntoTorre w p)
    (hdet : IsUnit (hessianoAjustado (p.map pesoTorre)).det)
    (q : ℝ → Matrix (Fin n) (Fin n) ℝ) (hq0 : q 0=p)
    (hq : ∀ i j, HasDerivAt (fun t => q t i j) (respuestaWard p (i,j) e) 0)
    (hz : ∀ i j, p i j=0 → ∀ t, q t i j=0) :
    HasDerivAt (fun t : ℝ => entropiaTorre
      (Matrix.of fun i j => w i j*Real.exp (t*(if (i,j)=e then 1 else 0))) (q t))
      (p e.1 e.2) 0 := by
  obtain ⟨hd,hl,u,v,hs⟩ := hp
  obtain ⟨hr,hc⟩ := ward_respuesta_cero p hdet e
  let w' (i j : Fin n) : ℝ := if (i,j)=e then 1 else 0
  have H (i j : Fin n) : HasDerivAt (fun t : ℝ =>
      -(q t i j)*Real.log (q t i j/(w i j*Real.exp (t*w' i j)))+
      (1-q t i j)*Real.log (1-q t i j))
      (p i j*w' i j-(2+u i+v j)*respuestaWard p (i,j) e) 0 := by
    by_cases h : p i j=0
    · have h' : respuestaWard p (i,j) e=0 := by
        have hh := hq i j
        simp_rw [hz i j h] at hh
        exact hh.unique (hasDerivAt_const 0 0)
      simp [hz i j h,h,h']
      exact hasDerivAt_const 0 0
    · have hh := entropia_marcada_escalar ((mem_doublyStochastic_iff_sum.mp hd).1 i j |>.lt_of_ne' h)
        (hl i j) (hs i j) (congrFun (congrFun hq0 i) j) (hq i j) (a:=w' i j)
      simpa [add_assoc] using hh
  have total := HasDerivAt.sum (u:=univ) (fun i _ => HasDerivAt.sum (u:=univ) (fun j _ => H i j))
  convert total using 1
  · ext t
    simp [entropiaTorre,sumaCeldas,w']
  have hz' : (∑ i,∑ j,(2+u i+v j)*respuestaWard p (i,j) e)=0 := by
    simp only [add_mul,sum_add_distrib,← mul_sum,hr,mul_zero,zero_add]
    rw [sum_comm]; simp [← mul_sum,hc]
  simp only [sum_sub_distrib,hz',sub_zero]
  obtain ⟨r,c⟩ := e
  have H' (i : Fin n) : (∑ j, p i j*w' i j)=if i=r then p r c else 0 := by
    by_cases hi : i=r <;> simp [w',Prod.mk.injEq,hi,mul_ite]
  simp [H']

end Erdos725.Articulo1
