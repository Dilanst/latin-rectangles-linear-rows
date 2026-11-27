import Erdos725Articulo1.TerminosFisicosH7
import Erdos725Articulo1.SumaUniformeH7
import Erdos725Articulo1.BordeFisicoH7
import Erdos725Articulo1.ParticionWardH7
import Erdos725Articulo1.AccionMenorFisico

open Matrix Finset

namespace Erdos725.Articulo1

variable {n : ℕ}

noncomputable def perdidaAccionH7 (p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (e : CeldaH7 (n+1)) (q : Matrix (Fin n) (Fin n) ℝ) :=
  sumaCeldas (fun i j => valorDualRel (p (e.1.succAbove i) (e.2.succAbove j)) (q i j))

noncomputable def restoFisicoH7 (w p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (e : CeldaH7 (n+1)) (q : Matrix (Fin n) (Fin n) ℝ) :=
  predictorTorre (w.submatrix e.1.succAbove e.2.succAbove) q-predictorTorre w p-
    Real.log (p e.1 e.2/w e.1 e.2)-Real.log (1+correccionWard p e)

/-- Descomposición del logaritmo del factor predictor en la acción y los tres bloques de Schur. -/
theorem identidad_resto_fisico_H7 (hn : 0<n) (w p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (e : CeldaH7 (n+1)) (q : Matrix (Fin n) (Fin n) ℝ) (hp : PuntoTorre w p)
    (hq : PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q) (hx : 0<p e.1 e.2)
    (ha : IsUnit (bloqueMarcado (p.map pesoTorre) e.1 e.2).det)
    (hg : IsUnit (hessianoAjustado (p.map pesoTorre)).det)
    (hgq : IsUnit (hessianoAjustado (q.map pesoTorre)).det) :
    restoFisicoH7 w p e q= -perdidaAccionH7 p e q+L1H7 p e.1 e.2+L2H7 p q e+
      L3H7 p e q-Real.log (1+correccionWard p e) := by
  obtain ⟨hds,hs,z,y,hz⟩ := hp
  obtain ⟨hdsq,hsq,a,b,hab⟩ := hq
  have h1 := identidad_accion_insercion w p hds hs z y hz e.1 e.2 hx q hdsq hsq a b hab
  have h2 := diferencia_dual_por_casillas (w.submatrix e.1.succAbove e.2.succAbove)
    (p.submatrix e.1.succAbove e.2.succAbove) q (fun _ _ => nonneg_of_mem_doublyStochastic hds)
    (fun i j => hs _ _) hdsq hsq (z ∘ e.1.succAbove) (y ∘ e.2.succAbove) a b (fun i j => hz _ _) hab
  have h3 := diferencia_prefactor_schur hn w p e.1 e.2 q ha hg.ne_zero hgq.ne_zero
  dsimp only at h1 h3
  rw [h2] at h1
  dsimp only [restoFisicoH7,perdidaAccionH7,L1H7,L2H7,L3H7,perturbacionSchur,
    Matrix.submatrix_apply,sumaCeldas] at *
  linear_combination h1+h3

/-- Suma de los restos evaluados en las matrices físicas, con sus constantes independientes. -/
theorem cota_resto_fisico_H7 (hn : 0<n) (w p : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (e : CeldaH7 (n+1)) (q : Matrix (Fin n) (Fin n) ℝ) (hp : PuntoTorre w p)
    (hq : PuntoTorre (w.submatrix e.1.succAbove e.2.succAbove) q) (hx : 0<p e.1 e.2)
    (ha : IsUnit (bloqueMarcado (p.map pesoTorre) e.1 e.2).det)
    (hg : IsUnit (hessianoAjustado (p.map pesoTorre)).det)
    (hgq : IsUnit (hessianoAjustado (q.map pesoTorre)).det)
    {a g A B C D E F : ℝ} (hmax : ∀i j,p i j≤a) (hsmall : a≤1/8)
    (hGreen : ∀i j,abs (greenTorre p i j-(1 : Matrix (LineaT (n+1)) (LineaT (n+1)) ℝ) i j)≤g)
    (hA : |perdidaAccionH7 p e q-principalAccionH7 p e|≤A)
    (hB : |L1H7 p e.1 e.2-((∑j,(pesoTorre (p e.1 j)-p e.1 j))+(∑i,(pesoTorre (p i e.2)-p i e.2)))/2|≤B)
    (hC : |L2H7 p q e+S1H7 p e|≤C)
    (hD : |errorLogSchur p e q|≤D)
    (hE : |iH7 p q e+2*(1-p e.1 e.2)-S2H7 p e-4*S1H7 p e|≤E)
    (hF : |Real.log (1+correccionWard p e)-(S3H7 p e+2*S4H7 p e+S2H7 p e+2*S1H7 p e-
      (greenCasillas p e e-2)-2*p e.1 e.2)/2|≤F) :
    |restoFisicoH7 w p e q|≤(23/3)*a^2+(8/3)*a*g+A+B+C+D+E/2+F := by
  let μ := ∑ j,(pesoTorre (p e.1 j)-p e.1 j)
  let ν := ∑ i,(pesoTorre (p i e.2)-p i e.2)
  let cub := (∑j,cuboPesoH7 (p e.1 j))+(∑i,cuboPesoH7 (p i e.2))
  let G := greenTorre p
  let gr := G (.inl e.1) (.inl e.1)
  let gc := G (.inr e.2) (.inr e.2)
  let gx := G (.inl e.1) (.inr e.2)
  let x := p e.1 e.2
  let τ := pesoTorre x
  obtain ⟨_,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hp.1
  have hm1 : (∑ j,pesoTorre (p e.1 j))=1+μ := by dsimp [μ]; rw [sum_sub_distrib,hr];ring
  have hm2 : (∑ i,pesoTorre (p i e.2))=1+ν := by dsimp [ν]; rw [sum_sub_distrib,hc];ring
  have hsym : G (.inr e.2) (.inl e.1)=gx :=
    congrFun (congrFun (simetria_inversa_hessiano (p.map pesoTorre)) (.inl e.1)) (.inr e.2)
  have hcell : greenCasillas p e e=gr+2*gx+gc := by
    change gr+gx+G (.inr e.2) (.inl e.1)+gc=_
    rw [hsym];ring
  have hp0 : principalAccionH7 p e=((1+μ)*(gr+gx)+(1+ν)*(gc+gx))/2-1+τ*(gr+2*gx+gc)/2 := by
    rw [principalAccionH7,hm1,hm2,hcell]
    change ((1+μ)*(gr+gx)+(1+ν)*(G (.inr e.2) (.inl e.1)+gc))/2-1+_=_
    rw [hsym,add_comm gx gc]
  have hi3 : iiiH7 p e=2/((n+1:ℕ):ℝ)-2+(1+μ)*gr+(1+ν)*gc+2*τ*gx := by rw [iiiH7,hm1,hm2]
  have h3 := contraccion_frontera_green p hg e.1 e.2
  dsimp only [Matrix.map_apply] at h3
  have hsg : iiH7 p e-S3H7 p e=(2-gr)*(1+μ-τ)+(2-gc)*(1+ν-τ)-
      2*(1-1/(2*((n+1:ℕ):ℝ))-(1+μ)*gr-τ*gx)-2*(1-1/(2*((n+1:ℕ):ℝ))-(1+ν)*gc-τ*gx) := by
    rw [S3H7,suma_borde_erase_H7]
    rw [hm1,hm2] at h3
    exact h3
  have h4 : S4H7 p e=μ+ν-cub-2*τ*x := by
    rw [S4H7,suma_borde_erase_H7]
    have hh := suma_S4_frontera p hp.2.1 e.1 e.2
    dsimp only at hh
    dsimp only [μ,ν,cub,τ,x,Matrix.map_apply,excesoPesoH7] at hh ⊢
    linarith only [hh]
  rw [identidad_resto_fisico_H7 hn w p e q hp hq hx ha hg hgq]
  rw [hp0] at hA
  rw [←logdet_traza_fisica_H7 hn p e q ha hg] at hD
  rw [hcell] at hF
  exact suma_uniforme_H7 hA hB hC hD hE hF hi3 hsg h4 (cota_E_main_H7 p hp.1 hmax hsmall hGreen e.1 e.2)

end Erdos725.Articulo1
