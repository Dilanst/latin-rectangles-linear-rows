import Erdos725Articulo1.TerminosIncidencia
import Erdos725Articulo1.PotencialBloques

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

variable {n : ℕ}

theorem termino_green_delta (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D∈doublyStochastic ℝ (Fin n)) (hg : ‖D-U n‖<1) :
    let b := D-U n
    let W := b*CoefResidual.G b
    let p := -(CoefResidual.K b).diag
    let d := diagCentradoTorre D
    let z := zetaTorre D
    let s := aditivoTorre (potencialLinealTorre D)
    let τ := (bᵀ*b).trace
    let t := (CoefResidual.Der b).trace
    (n:ℝ)/2*sumaCeldas (fun i j => (D i j*s i j+2*D i j^2)*(greenEnCasilla D i j-2))=
      -1/2-τ/2-2*t-τ*t+(n:ℝ)/2*(z ⬝ᵥ p+2*(d ⬝ᵥ p)-
        4*sumaCeldas (fun i j => b i j^2*W i j)-z ⬝ᵥ (Propagador.simetrico D *ᵥ p)) := by
  let b := D-U n
  let W := b*CoefResidual.G b
  let p := -(CoefResidual.K b).diag
  let d := diagCentradoTorre D
  let z := zetaTorre D
  let s := aditivoTorre (potencialLinealTorre D)
  let τ := (bᵀ*b).trace
  let t := (CoefResidual.Der b).trace
  let ω := aditivoTorre z
  let π := aditivoTorre p
  let c := (1+τ)/n
  let u := 1/(n:ℝ)
  obtain ⟨_,_,hd,hp,_,hbW,hDb,hDW⟩ := centrado_momentos_delta hn D hD hg
  have hBP : ponderaDelta D (fun i j => b i j*π i j)=d ⬝ᵥ p := by rw [suma_ponderada_aditiva,hd]; rfl
  have hWZ : ponderaDelta D (fun i j => W i j*ω i j)=z ⬝ᵥ p := by
    rw [suma_ponderada_aditiva,hp,dotProduct_comm]
  have hBW := pondera_mixto_bW D
  dsimp only at hBW
  rw [hbW] at hBW
  obtain ⟨h0,hZ,hP,hZP⟩ := momentos_aditivos_delta D hD z p (sumas_zeta_torre hn D hD hg) (sumas_p_torre b)
  change ponderaDelta D (fun i j => b i j*W i j)=sumaCeldas (fun i j => b i j^2*W i j)+u*t at hBW
  change ponderaDelta D ω=2*τ at hZ
  change ponderaDelta D π=2*t at hP
  change ponderaDelta D (fun i j => ω i j*π i j)=z ⬝ᵥ p+z ⬝ᵥ (Propagador.simetrico D *ᵥ p)+2*τ*t/n at hZP
  change ponderaDelta D b=τ at hDb
  change ponderaDelta D W=t at hDW
  have hpot (i j) : s i j= -ω i j+(τ-1)/n := by
    simp only [s,ω,z,aditivoTorre,potencial_en_bloques hn D hD hg]
    dsimp only [τ,b]; ring
  have hgreen (i j) : greenEnCasilla D i j-2=π i j-2*W i j-u := green_casilla_descentrado hn D hD hg i j
  let f (i j : Fin n) := 2*(b i j*π i j)+(-1)*(ω i j*π i j)+c*π i j+
    (-4)*(b i j*W i j)+2*(W i j*ω i j)+(-2*c)*W i j+
    (-2*u)*b i j+u*ω i j+(-c*u)*1
  have he (i j) : (D i j*s i j+2*D i j^2)*(greenEnCasilla D i j-2)=D i j*f i j := by
    rw [hpot,hgreen]
    dsimp only [f,b,Matrix.sub_apply,U,Matrix.of_apply,c,u]
    ring
  change (n:ℝ)/2*sumaCeldas (fun i j => (D i j*s i j+2*D i j^2)*(greenEnCasilla D i j-2))=_
  rw [funext (fun i => funext (he i))]
  change (n:ℝ)/2*ponderaDelta D f=_
  simp only [f,ponderaDelta_suma,ponderaDelta_escalar,hBP,hWZ,hBW,h0,hZ,hP,hZP,hDb,hDW]
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  dsimp only [c,u,τ,t,z,p,d,b,W]
  field_simp
  ring

end Erdos725.Articulo1
