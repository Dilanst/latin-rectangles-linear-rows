import Erdos725Articulo1.NormaBloque

open Matrix Finset Set Polynomial Filter Asymptotics
open scoped Matrix.Norms.L2Operator Topology

namespace Erdos725.Articulo1.Diagramas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem desplaza_pos (Y : Matrix ι ι ℝ) (hy : Y.IsHermitian) {t : ℝ}
    (ht : ‖Y‖ < t) : (Y+t • (1 : Matrix ι ι ℝ)).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply hy.add
    simp [Matrix.IsHermitian]
  · intro x hx
    have hx' : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨i,hi⟩ := hx'
    have hs : 0 < ∑ j, x j ^ 2 :=
      sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
    have he : x ⬝ᵥ (Y *ᵥ x) = ∑ i, ∑ j, x i * Y i j * x j := by
      simp [dotProduct,mulVec,mul_sum,mul_assoc]
    have hb := (abs_le.mp (forma_cuadratica_le_norma Y x)).1
    rw [← he] at hb
    have hq : x ⬝ᵥ x = ∑ i, x i^2 := by simp [dotProduct,sq]
    simp only [star_trivial, add_mulVec, Matrix.smul_mulVec, one_mulVec,
      dotProduct_add,dotProduct_smul,smul_eq_mul,hq]
    linarith only [hb,mul_lt_mul_of_pos_right ht hs]

/-- Un coeficiente polinómico que se anula para toda covarianza positiva se anula también
en las matrices simétricas indefinidas. La prueba usa el polinomio en t de la recta Y+tI. -/
theorem extiende_cono (P : MvPolynomial (ι × ι) ℝ)
    (h : ∀ S : Matrix ι ι ℝ, S.PosDef → MvPolynomial.eval (fun k => S k.1 k.2) P = 0)
    (Y : Matrix ι ι ℝ) (hy : Y.IsHermitian) : MvPolynomial.eval (fun k => Y k.1 k.2) P = 0 := by
  let v (k : ι × ι) : ℝ[X] := C (Y k.1 k.2) + X * C ((1 : Matrix ι ι ℝ) k.1 k.2)
  let p := MvPolynomial.eval₂ C v P
  have he (t : ℝ) : p.eval t = MvPolynomial.eval (fun k => (Y+t • (1 : Matrix ι ι ℝ)) k.1 k.2) P := by
    dsimp only [p]
    rw [MvPolynomial.polynomial_eval_eval₂]
    have hc : (evalRingHom t).comp (C : ℝ →+* ℝ[X]) = RingHom.id ℝ := by ext; simp
    rw [hc]
    congr 1
    funext k
    simp [v]
    exact mul_comm _ _
  have hp : p = 0 := eq_zero_of_infinite_isRoot _ ((Set.Ioi_infinite (a:=‖Y‖)).mono (by
    intro t ht
    exact (he t).trans (h _ (desplaza_pos Y hy ht))))
  have hz := he 0
  simpa [hp] using hz.symm

/-- La cota de orden r sobre el semieje positivo fuerza la divisibilidad formal por Xʳ. -/
theorem divisible_del_rayo (p : ℝ[X]) (r : ℕ)
    (h : (fun t : ℝ => p.eval t) =O[𝓝[>] 0] (fun t => t^r)) : X^r ∣ p := by
  induction r generalizing p with
  | zero => simp
  | succ r ih =>
    have ht : Tendsto (fun t : ℝ => t^(r+1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.pow (r+1)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
    have hc := tendsto_nhds_unique (p.continuous.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)) (h.trans_tendsto ht)
    obtain ⟨q,hq⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero p).trans hc)
    obtain ⟨c,hc'⟩ := isBigO_iff.mp h
    have hr : (fun t : ℝ => q.eval t) =O[𝓝[>] 0] (fun t => t^r) := by
      apply IsBigO.of_bound c
      filter_upwards [hc',self_mem_nhdsWithin] with t hb ht
      have ht' : 0 < t := ht
      simp only [hq,eval_mul,eval_X,norm_mul,pow_succ] at hb
      rw [mul_comm ‖t‖,← mul_assoc] at hb
      exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr ht'.ne')
    obtain ⟨f,hf⟩ := ih q hr
    refine ⟨f,?_⟩
    rw [hq,hf,pow_succ']
    ring

/-- Comparación de todos los términos de grados ≤N a partir de cotas en rayos positivos
y especialización posterior a cualquier matriz simétrica [ap_colas.tex:84–91]. -/
theorem coeficientes_del_cono (N : ℕ) (P : ℕ → MvPolynomial (ι × ι) ℝ)
    (h : ∀ S : Matrix ι ι ℝ, S.PosDef →
      (fun t : ℝ => ∑ k ∈ range (N+1), MvPolynomial.eval (fun i => S i.1 i.2) (P k) * t^k)
        =O[𝓝[>] 0] (fun t => t^(N+1)))
    (Y : Matrix ι ι ℝ) (hy : Y.IsHermitian) (d : ℕ) (hd : d ≤ N) :
    MvPolynomial.eval (fun i => Y i.1 i.2) (P d) = 0 := by
  apply extiende_cono _ _ Y hy
  intro S hs
  let a (k : ℕ) := MvPolynomial.eval (fun i => S i.1 i.2) (P k)
  let p : ℝ[X] := ∑ k ∈ range (N+1), C (a k) * X^k
  have hp : (fun t : ℝ => p.eval t) =O[𝓝[>] 0] (fun t => t^(N+1)) := by
    simpa [p,a,eval_finset_sum] using h S hs
  obtain ⟨q,hq⟩ := divisible_del_rayo p (N+1) hp
  have hz : p.coeff d = 0 := by
    rw [hq, coeff_X_pow_mul',if_neg (by omega)]
  have hv : p.coeff d = a d := by
    simp [p,finset_sum_coeff,coeff_C_mul,coeff_X_pow,mem_range.mpr (by omega : d < N+1)]
  exact hv.symm.trans hz

end Erdos725.Articulo1.Diagramas
