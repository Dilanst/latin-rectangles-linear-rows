import Erdos725Articulo1.MomentosIncidencia

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

variable {n : ℕ}

theorem cubos_centrados_delta (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D∈doublyStochastic ℝ (Fin n)) (hg : ‖D-U n‖<1) :
    let b := D-U n
    (4/3:ℝ)*n*sumaCeldas (fun i j => D i j^3)=
      4/3+4*(bᵀ*b).trace+(4/3:ℝ)*n*sumaCeldas (fun i j => b i j^3) := by
  let b := D-U n
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  obtain ⟨hb,_,_,_,h2,_,_,_⟩ := centrado_momentos_delta hn D hD hg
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

theorem cuadrados_lineas_delta (hn : 0<n) (q d : Fin n ⊕ Fin n→ℝ) (τ : ℝ)
    (hq : ∀a,q a=d a+1/n) (hd : (∑a,d a)=2*τ) :
    -(1/4:ℝ)*n*(∑ a,q a^2)= -1/2-τ-(n:ℝ)/4*(d ⬝ᵥ d) := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have he (a) : q a^2=d a*d a+(2/n)*d a+1/(n:ℝ)^2 := by rw [hq]; ring
  simp only [he,sum_add_distrib,← mul_sum,hd,sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,
    Nat.cast_add,nsmul_eq_mul,dotProduct]
  field_simp
  ring

theorem momentos_aditivos_delta (D : Matrix (Fin n) (Fin n) ℝ) (hD : D∈doublyStochastic ℝ (Fin n))
    (z p : Fin n ⊕ Fin n→ℝ) {τ t : ℝ}
    (hz : (∑i,z (.inl i))=τ ∧ (∑j,z (.inr j))=τ)
    (hp : (∑i,p (.inl i))=t ∧ (∑j,p (.inr j))=t) :
    ponderaDelta D (fun _ _ => 1)=(n:ℝ) ∧
    ponderaDelta D (aditivoTorre z)=2*τ ∧ ponderaDelta D (aditivoTorre p)=2*t ∧
    ponderaDelta D (fun i j => aditivoTorre z i j*aditivoTorre p i j)=
      z ⬝ᵥ p+z ⬝ᵥ (Propagador.simetrico D *ᵥ p)+2*τ*t/n := by
  obtain ⟨_,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
  have hma : margenesDelta D=fun _ => 1 := by ext a; cases a <;> simp [margenesDelta,hr,hc]
  refine ⟨by simp [ponderaDelta,sumaCeldas,hr],?_,?_,?_⟩
  · simp only [ponderaDelta,suma_margenes_delta,hma,dotProduct,one_mul,Fintype.sum_sum_type,hz.1,hz.2]; ring
  · simp only [ponderaDelta,suma_margenes_delta,hma,dotProduct,one_mul,Fintype.sum_sum_type,hp.1,hp.2]; ring
  · simpa only [ponderaDelta,← mul_assoc,hz.1,hz.2,hp.1,hp.2,← two_mul,mul_assoc] using mixto_de_lineas D hD z p

theorem cuadrado_potencial_delta (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D∈doublyStochastic ℝ (Fin n)) (s : Fin n→Fin n→ℝ) (z : Fin n ⊕ Fin n→ℝ) {τ : ℝ}
    (hs : ∀i j,s i j= -aditivoTorre z i j+(τ-1)/n)
    (hz : (∑i,z (.inl i))=τ ∧ (∑j,z (.inr j))=τ) :
    -(1/2:ℝ)*n*ponderaDelta D (fun i j => s i j^2)=
      -1/2-τ+τ^2/2-(n:ℝ)/2*(z ⬝ᵥ z+z ⬝ᵥ (Propagador.simetrico D *ᵥ z)) := by
  let c := (τ-1)/n
  let w := aditivoTorre z
  obtain ⟨h0,h1,_,h2⟩ := momentos_aditivos_delta D hD z z hz hz
  have he (i j) : s i j^2=w i j*w i j+(-2*c)*w i j+(c^2)*1 := by rw [hs]; dsimp [w,c]; ring
  rw [funext (fun i => funext (he i))]
  rw [ponderaDelta_suma,ponderaDelta_suma,ponderaDelta_escalar D (-2*c),ponderaDelta_escalar D (c^2)]
  rw [h0,h1,h2]
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  dsimp [c]
  field_simp
  ring

end Erdos725.Articulo1
