import Erdos725Articulo1.DerivadaPredictor

open Finset Matrix Filter
open scoped Topology
namespace Erdos725.Articulo1

private theorem margenes_de_defecto_nulo {n : ℕ} (hn : 0<n) (p q : Matrix (Fin n) (Fin n) ℝ)
    (hp : p∈doublyStochastic ℝ (Fin n)) (z : LineaT n→ℝ)
    (h : ∀ a,(∑ j,masaBloque (q-p) a j)+(mediaSignada n *ᵥ z) a=0) :
    (∀ i,∑ j,q i j=1) ∧ (∀ j,∑ i,q i j=1) := by
  let s := (signoLinea ⬝ᵥ z)/(2*n)
  have hh (i : LineaT n) : (mediaSignada n *ᵥ z) i=signoLinea i*s := by
    simp only [s,mulVec,dotProduct,mediaSignada,Matrix.of_apply,← mul_div_assoc,mul_sum,div_mul_eq_mul_div,mul_assoc]
    rw [sum_div]
  obtain ⟨_,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hp
  have H (i : Fin n) : (∑ j,q i j)=1-s := by
    have H := h (.inl i)
    rw [hh] at H
    simp [masaBloque,signoLinea,Fintype.sum_sum_type,sum_sub_distrib,hr] at H
    linarith
  have H' (j : Fin n) : (∑ i,q i j)=1+s := by
    have H := h (.inr j)
    rw [hh] at H
    simp [masaBloque,signoLinea,Fintype.sum_sum_type,sum_sub_distrib,hc] at H
    linarith
  have tot := sum_comm (f:=fun i j : Fin n => q i j) (s:=univ) (t:=univ)
  simp only [H,H',sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at tot
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have he := mul_left_cancel₀ hn'.ne' tot
  have hz : s=0 := by linarith only [he]
  simpa [hz] using And.intro H H'

/-- La derivada se obtiene en una rama de puntos estacionarios de los pesos alterados. -/
theorem rama_fisica_del_predictor {n : ℕ} (w p : Matrix (Fin n) (Fin n) ℝ) (e : Fin n × Fin n)
    (hp : PuntoTorre w p) (hs : ∀ i j,p i j≤1/8) (hd : IsUnit (hessianoAjustado (p.map pesoTorre)).det) :
    let v (t : ℝ) := Matrix.of fun i j => w i j*Real.exp (t*(if (i,j)=e then 1 else 0))
    ∃ q : ℝ → Matrix (Fin n) (Fin n) ℝ, q 0=p ∧ (∀ᶠ t in 𝓝 0,PuntoTorre (v t) (q t)) ∧
      HasDerivAt (fun t => predictorTorre (v t) (q t)) (p e.1 e.2*(1+correccionWard p e)) 0 := by
  let m : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if (i,j)=e then 1 else 0
  obtain ⟨z,hz,hb,hr⟩ := derivada_peso_marcado p hp.2.1 hd e
  let q (t : ℝ) := raizVariada p m (t,z t)
  change ∀ i j,HasDerivAt (fun t => q t i j) _ 0 at hr
  have h0 : q 0=p := by
    ext i j
    have he : 1-4*(p i j*(1-p i j))=(1-2*p i j)^2 := by ring
    simp [q,raizVariada,raizTorre,hz,he,Real.sqrt_sq (by linarith [hs i j]:0≤1-2*p i j)]
  have hzero (i j : Fin n) (h : p i j=0) (t : ℝ) : q t i j=0 := by simp [q,raizVariada,raizTorre,h]
  refine ⟨q,h0,?_,derivada_predictor_por_Ward w p e hp hs hd q h0 hr hzero⟩
  have hL : ∀ᶠ t in 𝓝 0,∀ i j,q t i j<1/2 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    exact (hr i j).continuousAt.eventually_lt_const (by change q 0 i j<1/2; rw [h0]; exact hp.2.1 _ _)
  obtain ⟨hm,hsmall,a,b,hab⟩ := hp
  filter_upwards [hb,hL] with t ht hq
  have hmar := margenes_de_defecto_nulo (Fin.pos e.1) p (q t) hm (z t) (congrFun ht)
  have hroot (i j : Fin n) : 0≤q t i j ∧ q t i j*(1-q t i j)=
      p i j*(1-p i j)*Real.exp (t*m i j+z t (.inl i)+z t (.inr j)) := by
    let u := p i j*(1-p i j)*Real.exp (t*m i j+z t (.inl i)+z t (.inr j))
    have hU : 0≤u := mul_nonneg (mul_nonneg (nonneg_of_mem_doublyStochastic hm) (by linarith [hsmall i j]))
      (Real.exp_pos _).le
    have hQ : q t i j=(1-Real.sqrt (1-4*u))/2 := rfl
    have h' := hq i j
    rw [hQ] at h'
    have hv := Real.sqrt_pos.mp (by linarith : 0<Real.sqrt (1-4*u))
    have sqr := Real.sq_sqrt hv.le
    rw [hQ]
    change _ ∧ _=u
    constructor <;> nlinarith only [hU,sqr,h',Real.sqrt_nonneg (1-4*u)]
  refine ⟨mem_doublyStochastic_iff_sum.mpr ⟨fun i j => (hroot i j).1,hmar⟩,hq,
    (fun i => a i+z t (.inl i)),(fun j => b j+z t (.inr j)),?_⟩
  intro i j
  rw [(hroot i j).2,hab]
  change _=w i j*Real.exp (t*m i j)*Real.exp _
  simp only [mul_assoc,← Real.exp_add]
  congr 2
  ring

end Erdos725.Articulo1
