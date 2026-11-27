import Erdos725Articulo1.PotencialReal

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo1

variable {n : ℕ}

theorem mixto_de_lineas_real (D : Matrix (Fin n) (Fin n) ℝ) (hD : MargenesUno D)
    (z p : Fin n ⊕ Fin n→ℝ) :
    sumaCeldas (fun i j => D i j*aditivoTorre z i j*aditivoTorre p i j)=
      z ⬝ᵥ p+z ⬝ᵥ (Propagador.simetrico D *ᵥ p)+
      ((∑ i,z (.inl i))*(∑ j,p (.inr j))+(∑ j,z (.inr j))*(∑ i,p (.inl i)))/n := by
  obtain ⟨hf,hc⟩ := hD
  let b := D-U n
  have hx (i j : Fin n) : D i j*aditivoTorre z i j*aditivoTorre p i j =
      D i j*(z (.inl i)*p (.inl i))+D i j*(z (.inr j)*p (.inr j))+
      z (.inl i)*(b i j*p (.inr j))+z (.inr j)*(b i j*p (.inl i))+
      (z (.inl i)*p (.inr j)+z (.inr j)*p (.inl i))/n := by
    simp only [b,Matrix.sub_apply,U,Matrix.of_apply,aditivoTorre]
    ring
  simp only [sumaCeldas,hx,sum_add_distrib,dotProduct,mulVec,Fintype.sum_sum_type,Propagador.simetrico,
    fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,
    zero_mul,sum_const_zero,zero_add,add_zero,Matrix.transpose_apply]
  rw [sum_comm (f:=fun i j => D i j*(z (.inr j)*p (.inr j)))]
  simp only [← sum_mul,hf,hc,one_mul]
  rw [sum_comm (f:=fun i j => z (.inr j)*(b i j*p (.inl i)))]
  simp only [← mul_sum,← sum_div,sum_add_distrib]
  rw [sum_comm (f:=fun i j => z (.inr j)*p (.inl i))]
  simp only [← mul_sum,← sum_mul,b]
  ring

theorem centrado_momentos_delta_real (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : MargenesUno D) (hg : ‖D-U n‖<1) :
    let b := D-U n
    let W := b*CoefResidual.G b
    let d := Sum.elim (Matrix.diag (b*bᵀ)) (Matrix.diag (bᵀ*b))
    let p := -(CoefResidual.K b).diag
    let τ := (bᵀ*b).trace
    let t := (CoefResidual.Der b).trace
    margenesDelta b=0 ∧ margenesDelta W=0 ∧
      margenesDelta (fun i j => D i j*b i j)=d ∧ margenesDelta (fun i j => D i j*W i j)=p ∧
      sumaCeldas (fun i j => b i j^2)=τ ∧ sumaCeldas (fun i j => b i j*W i j)=t ∧
      ponderaDelta D b=τ ∧ ponderaDelta D W=t := by
  let b := D-U n
  let W := b*CoefResidual.G b
  obtain ⟨hr,hc⟩ := hD
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hbF (i) : ∑ j,b i j=0 := by simp [b,U,sum_sub_distrib,hr,hn']
  have hbC (j) : ∑ i,b i j=0 := by simp [b,U,sum_sub_distrib,hc,hn']
  have hb : margenesDelta b=0 := by ext a; cases a <;> simp [margenesDelta,hbF,hbC]
  have hW := margenes_W_torre b hg hbF hbC
  have hB : margenesDelta (fun i j => b i j*b i j)=Sum.elim (Matrix.diag (b*bᵀ)) (Matrix.diag (bᵀ*b)) := by
    ext a; cases a <;> simp [margenesDelta,Matrix.mul_apply]
  have hBW := margenes_producto_bW b
  have hd := (margen_ponderado_delta D b hb).trans hB
  have hp := (margen_ponderado_delta D W hW).trans hBW
  have hsum : ∑ i, (b*bᵀ) i i=(bᵀ*b).trace := Matrix.trace_mul_comm b bᵀ
  have h2 : sumaCeldas (fun i j => b i j^2)=(bᵀ*b).trace := by
    simp only [sq,suma_de_margen_delta,hB,Sum.elim_inl,Matrix.diag_apply]
    exact hsum
  have hT := (sumas_p_torre b).1
  have hbW : sumaCeldas (fun i j => b i j*W i j)=(CoefResidual.Der b).trace := by
    rw [suma_de_margen_delta,hBW,hT]
  have hDb : ponderaDelta D b=(bᵀ*b).trace := by rw [ponderaDelta,suma_de_margen_delta,hd]; exact hsum
  have hDW : ponderaDelta D W=(CoefResidual.Der b).trace := by rw [ponderaDelta,suma_de_margen_delta,hp,hT]
  exact ⟨hb,hW,hd,hp,h2,hbW,hDb,hDW⟩

theorem cubos_centrados_delta_real (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : MargenesUno D) (hg : ‖D-U n‖<1) :
    let b := D-U n
    (4/3:ℝ)*n*sumaCeldas (fun i j => D i j^3)=
      4/3+4*(bᵀ*b).trace+(4/3:ℝ)*n*sumaCeldas (fun i j => b i j^3) := by
  let b := D-U n
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  obtain ⟨hb,_,_,_,h2,_,_,_⟩ := centrado_momentos_delta_real hn D hD hg
  have h0 : sumaCeldas b=0 := by rw [suma_de_margen_delta,hb]; simp
  have he (i j) : D i j^3=b i j^3+(3/n)*b i j^2+(3/(n:ℝ)^2)*b i j+1/(n:ℝ)^3 := by
    simp only [b,Matrix.sub_apply,U,Matrix.of_apply]
    ring
  have hsum : sumaCeldas (fun i j => D i j^3)=sumaCeldas (fun i j => b i j^3)+
      (3/n)*sumaCeldas (fun i j => b i j^2)+(3/(n:ℝ)^2)*sumaCeldas b+(n:ℝ)^2*(1/(n:ℝ)^3) := by
    simp only [sumaCeldas,he,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [hsum,h2,h0]
  field_simp
  ring

theorem momentos_aditivos_delta_real (D : Matrix (Fin n) (Fin n) ℝ) (hD : MargenesUno D)
    (z p : Fin n ⊕ Fin n→ℝ) {τ t : ℝ}
    (hz : (∑i,z (.inl i))=τ ∧ (∑j,z (.inr j))=τ)
    (hp : (∑i,p (.inl i))=t ∧ (∑j,p (.inr j))=t) :
    ponderaDelta D (fun _ _ => 1)=(n:ℝ) ∧
    ponderaDelta D (aditivoTorre z)=2*τ ∧ ponderaDelta D (aditivoTorre p)=2*t ∧
    ponderaDelta D (fun i j => aditivoTorre z i j*aditivoTorre p i j)=
      z ⬝ᵥ p+z ⬝ᵥ (Propagador.simetrico D *ᵥ p)+2*τ*t/n := by
  obtain ⟨hr,hc⟩ := hD
  have hma : margenesDelta D=fun _ => 1 := by ext a; cases a <;> simp [margenesDelta,hr,hc]
  refine ⟨by simp [ponderaDelta,sumaCeldas,hr],?_,?_,?_⟩
  · simp only [ponderaDelta,suma_margenes_delta,hma,dotProduct,one_mul,Fintype.sum_sum_type,hz.1,hz.2]; ring
  · simp only [ponderaDelta,suma_margenes_delta,hma,dotProduct,one_mul,Fintype.sum_sum_type,hp.1,hp.2]; ring
  · simpa only [ponderaDelta,← mul_assoc,hz.1,hz.2,hp.1,hp.2,← two_mul,mul_assoc] using mixto_de_lineas_real D ⟨hr,hc⟩ z p

theorem cuadrado_potencial_delta_real (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : MargenesUno D) (s : Fin n→Fin n→ℝ) (z : Fin n ⊕ Fin n→ℝ) {τ : ℝ}
    (hs : ∀i j,s i j= -aditivoTorre z i j+(τ-1)/n)
    (hz : (∑i,z (.inl i))=τ ∧ (∑j,z (.inr j))=τ) :
    -(1/2:ℝ)*n*ponderaDelta D (fun i j => s i j^2)=
      -1/2-τ+τ^2/2-(n:ℝ)/2*(z ⬝ᵥ z+z ⬝ᵥ (Propagador.simetrico D *ᵥ z)) := by
  let c := (τ-1)/n
  let w := aditivoTorre z
  obtain ⟨h0,h1,_,h2⟩ := momentos_aditivos_delta_real D hD z z hz hz
  have he (i j) : s i j^2=w i j*w i j+(-2*c)*w i j+(c^2)*1 := by rw [hs]; dsimp [w,c]; ring
  rw [funext (fun i => funext (he i))]
  rw [ponderaDelta_suma,ponderaDelta_suma,ponderaDelta_escalar D (-2*c),ponderaDelta_escalar D (c^2)]
  rw [h0,h1,h2]
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  dsimp [c]
  field_simp
  ring

end Erdos725.Articulo1
