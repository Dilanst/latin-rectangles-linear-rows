import Erdos725Articulo1.TerminoGreenDelta

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Lema A.10(c). Normalización completa de la fórmula física de incidencia, incluidos
los cuatro sumandos y la constante de Stirling [ap_formas.tex:57–fin]. -/
theorem delta_incidencia_eq_matriz {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D∈doublyStochastic ℝ (Fin n)) (hg : ‖D-U n‖<1) :
    deltaIncidencia D=deltaTorreMatriz D := by
  let b := D-U n
  let W := b*CoefResidual.G b
  let S := Propagador.simetrico D
  let p := -(CoefResidual.K b).diag
  let d := diagCentradoTorre D
  let z := zetaTorre D
  let s := aditivoTorre (potencialLinealTorre D)
  let τ := (bᵀ*b).trace
  let t := (CoefResidual.Der b).trace
  let Gc (i j : Fin n) := (D i j*s i j+2*D i j^2)*(greenEnCasilla D i j-2)
  have hd : ∑ a,d a=2*τ := by
    simp only [d,diagCentradoTorre,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Matrix.diag_apply]
    change (b*bᵀ).trace+(bᵀ*b).trace=2*τ
    rw [Matrix.trace_mul_comm b bᵀ]
    dsimp [τ]; ring
  have hs (i j) : s i j= -aditivoTorre z i j+(τ-1)/n := by
    simp only [s,z,aditivoTorre,potencial_en_bloques hn D hD hg]
    dsimp only [τ,b]; ring
  have hcube := cubos_centrados_delta hn D hD hg
  have hq := cuadrados_lineas_delta hn (masaCuadradaLinea D) d τ (masa_cuadrada_descentrada hn D hD) hd
  have hs2 := cuadrado_potencial_delta hn D hD s z hs (sumas_zeta_torre hn D hD hg)
  have hgr := termino_green_delta hn D hD hg
  change (4/3:ℝ)*n*sumaCeldas (fun i j => D i j^3)=4/3+4*τ+(4/3:ℝ)*n*sumaCeldas (fun i j => b i j^3) at hcube
  change (n:ℝ)/2*sumaCeldas Gc = -1/2-τ/2-2*t-τ*t+(n:ℝ)/2*(z ⬝ᵥ p+2*(d ⬝ᵥ p)-
      4*sumaCeldas (fun i j => b i j^2*W i j)-z ⬝ᵥ (S *ᵥ p)) at hgr
  have hsplit : deltaIncidencia D=1/12+(4/3:ℝ)*n*sumaCeldas (fun i j => D i j^3)+
      (-(1/4:ℝ)*n*(∑ a,(masaCuadradaLinea D a)^2))+
      (-(1/2:ℝ)*n*ponderaDelta D (fun i j => s i j^2))+(n:ℝ)/2*sumaCeldas Gc := by
    simp only [deltaIncidencia,Gc,s,ponderaDelta,sumaCeldas,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_div]
    ring
  rw [hsplit,hcube,hq,hs2,hgr]
  change _= -1/12+(3/2)*τ+τ^2/2-2*t-τ*t+(n:ℝ)*((4/3)*sumaCeldas (fun i j => b i j^3)-
      2*sumaCeldas (fun i j => b i j^2*W i j)+terminoCorreccion S z d p)
  unfold terminoCorreccion
  dsimp only [S]
  ring

/-- Identidad fe + δ₁ = φ_T para la expresión de incidencia, con el Green y el potencial
de la matriz biestocástica dada. -/
theorem identidad_torre_incidencia {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D∈doublyStochastic ℝ (Fin n)) (hg : ‖D-U n‖<1) :
    fe D+deltaIncidencia D=phiTorre D := by
  rw [delta_incidencia_eq_matriz hn D hD hg,identidad_torre_matricial D hg]

end Erdos725.Articulo1
