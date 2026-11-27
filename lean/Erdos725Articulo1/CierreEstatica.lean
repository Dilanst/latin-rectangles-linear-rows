import Erdos725Articulo1.MediaTaylorGamma

open Finset Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

variable {K : ℕ}

/-- Determinante que normaliza la integral de (F1). -/
noncomputable def detNormal (D : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  (1 - (D-U K)ᵀ*(D-U K)).det

/-- Integrando ℛ_b(K/t)/h(1) de la estimación estática. -/
noncomputable def integrandoEstatico (D : Matrix (Fin K) (Fin K) ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (detNormal D) * polinomioMenores (D-U K) (K/t)

private theorem integrable_estatico (D : Matrix (Fin K) (Fin K) ℝ) :
    IntegrableGamma K (integrandoEstatico D) := by
  unfold IntegrableGamma integrandoEstatico polinomioMenores densidadGamma
  simp only [mul_sum, sum_mul]
  apply integrable_finset_sum
  intro I _
  have hc : I.card ≤ K := by simpa using card_le_univ I
  convert (integrable_gamma_potencia hc).const_mul (Real.sqrt (detNormal D)*sumaMenores (D-U K) I) using 1
  ext t
  ring

theorem media_estatica_F1 (D : Matrix (Fin K) (Fin K) ℝ) (hK : 0<K) :
    mediaGamma K (integrandoEstatico D) = Real.sqrt (detNormal D)*((K : ℝ)^K*D.permanent/K.factorial) := by
  rw [F1_gamma_permanente D hK]
  unfold mediaGamma integrandoEstatico
  simp only [mul_assoc,integral_const_mul]

private theorem calE_log_media (D : Matrix (Fin K) (Fin K) ℝ) (hK : 0<K) (hd : 0<detNormal D)
    (hp : 0 < mediaGamma K (integrandoEstatico D)) : calE D = Real.log (mediaGamma K (integrandoEstatico D)) := by
  rw [media_estatica_F1 D hK] at hp ⊢
  have hper := pos_of_mul_pos_right hp (Real.sqrt_nonneg _)
  rw [Real.log_mul (Real.sqrt_pos.mpr hd).ne' hper.ne',Real.log_sqrt hd.le]
  change _ + Real.log (detNormal D)/2 = _
  ring

private theorem cierre_log {Y f A B N : ℝ} (hN : 1 ≤ N) (hB : 0 ≤ B)
    (hgr : 2*(A+B) ≤ N) (hf : |f| ≤ A) (hE : |Y-(1+f/N)| ≤ B/N^2) :
    0<Y ∧ |Real.log Y - f/N| ≤ (2*(A+B)^2+B)/N^2 := by
  have hn : 0<N := by linarith
  have hcur : |Y-1| ≤ (A+B)/N := by
    have h := abs_sub_le Y (1+f/N) 1
    rw [show 1+f/N-1=f/N by ring,abs_div,abs_of_pos hn] at h
    have hsq : N ≤ N^2 := by nlinarith only [mul_nonneg hn.le (sub_nonneg.mpr hN)]
    have h2 := hE.trans (div_le_div_of_nonneg_left hB hn hsq)
    exact h.trans ((add_le_add h2 (div_le_div_of_nonneg_right hf hn.le)).trans_eq (by ring))
  have hhalf : |Y-1| ≤ 1/2 := hcur.trans ((div_le_iff₀ hn).mpr (by linarith))
  have hy : 0<Y := by linarith [(abs_le.mp hhalf).1]
  have hlog := Real.abs_log_sub_add_sum_range_le (x:=1-Y) (by rw [abs_sub_comm]; linarith) 1
  norm_num [sum_range_succ] at hlog
  rw [abs_sub_comm 1 Y] at hlog
  have hrem : |Real.log Y - (Y-1)| ≤ 2*((A+B)/N)^2 := by
    have he := (le_div_iff₀ (show 0<1-|Y-1| by linarith)).mp hlog
    have hre : |1-Y+Real.log Y| ≤ 2*|Y-1|^2 := by
      nlinarith only [he,sq_abs (Y-1),mul_nonneg (abs_nonneg (1-Y+Real.log Y)) (show 0≤1/2-|Y-1| by linarith)]
    rw [show Real.log Y-(Y-1) = 1-Y+Real.log Y by ring]
    exact hre.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hcur 2) (by norm_num))
  refine ⟨hy,?_⟩
  have h := abs_sub_le (Real.log Y) (Y-1) (f/N)
  rw [show Y-1-f/N=Y-(1+f/N) by ring] at h
  exact h.trans ((add_le_add hrem hE).trans_eq (by ring))

/-- Paso puntual de (F2), (F3) y las dos expansiones de Taylor al error integrado. -/
theorem producto_taylor_estatico {s N H W fs f p b c g A B : ℝ} (hN : 0 < N)
    (hH : |H| ≤ A) (hF3 : |W-(1+fs/N)| ≤ B/N^2)
    (hh : |H-(1+p*(s-1)+b*(s-1)^2+c*(s-1)^3)| ≤ A*(s-1)^4)
    (hf : |H*fs-(f+g*(s-1))| ≤ A*(s-1)^2) :
    |H*W-(1+f/N+(p+g/N)*(s-1)+b*(s-1)^2+c*(s-1)^3)| ≤
      A*B/N^2+A*(s-1)^4+A*(s-1)^2/N := by
  let e := W-(1+fs/N)
  let u := s-1
  let r := H-(1+p*u+b*u^2+c*u^3)
  let z := H*fs-(f+g*u)
  calc
    _ = |H*e+r+z/N| := by dsimp [e,u,r,z]; congr 1; ring
    _ ≤ |H*e|+|r|+|z/N| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_mul,abs_div,abs_of_pos hN]
      have ha := (abs_nonneg _).trans hH
      exact add_le_add (add_le_add ((mul_le_mul hH hF3 (abs_nonneg _) ha).trans_eq (by ring)) hh)
        (div_le_div_of_nonneg_right hf hN.le)

/-- Datos del apéndice en la ventana |s−1| ≤ δ. H representa h(s)/h(1), y `f` es la corrección
de primer orden. La contribución fuera de la ventana se mide con la densidad gamma completa. -/
structure DatosVentanaGamma (D : Matrix (Fin K) (Fin K) ℝ) (A δ : ℝ) where
  H : ℝ → ℝ
  W : ℝ → ℝ
  f : ℝ → ℝ
  p : ℝ
  b : ℝ
  c : ℝ
  g : ℝ
  detPos : 0 < detNormal D
  coeficientes : |f 1| ≤ A ∧ |p| ≤ A ∧ |b| ≤ A ∧ |c| ≤ A ∧ |g| ≤ A
  termino : fe D = f 1+b
  factor : ∀ s : ℝ, |s-1| ≤ δ → Real.sqrt (detNormal D) * polinomioMenores (D-U K) s = H s*W s
  cotaH : ∀ s : ℝ, |s-1| ≤ δ → |H s| ≤ A
  restoW : ∀ s : ℝ, |s-1| ≤ δ → |W s-(1+f s/K)| ≤ A/(K : ℝ)^2
  taylorH : ∀ s : ℝ, |s-1| ≤ δ → |H s-(1+p*(s-1)+b*(s-1)^2+c*(s-1)^3)| ≤ A*(s-1)^4
  taylorHf : ∀ s : ℝ, |s-1| ≤ δ → |H s*f s-(f 1+g*(s-1))| ≤ A*(s-1)^2
  cola : mediaGamma K (fun t => if δ < |(K : ℝ)/t-1| then |integrandoEstatico D t| else 0) ≤ A/(K : ℝ)^2

noncomputable def cotaCoefGamma (A : ℝ) := 1+2*A+A^2
noncomputable def cotaMediaGamma (A δ : ℝ) :=
  A+69*cotaCoefGamma A+64*(cotaCoefGamma A+4*cotaCoefGamma A*(1+1/δ)^4)

theorem media_estatica_de_ventana (D : Matrix (Fin K) (Fin K) ℝ) (hK : 8≤K)
    {A δ : ℝ} (hA : 0≤A) (hδ : 0<δ) (V : DatosVentanaGamma D A δ) :
    |mediaGamma K (integrandoEstatico D)-(1+fe D/K)| ≤ cotaMediaGamma A δ/(K : ℝ)^2 := by
  let N := (K : ℝ)
  let a : ℕ → ℝ := fun l => if l=0 then 1+V.f 1/N else if l=1 then V.p+V.g/N else if l=2 then V.b else V.c
  obtain ⟨hF,hp,hb,hc,hg⟩ := V.coeficientes
  have hn1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ K by omega)
  have hn0 : 0<N := by linarith
  have hG : 0 ≤ cotaCoefGamma A := by dsimp [cotaCoefGamma]; positivity
  have hAG : A ≤ cotaCoefGamma A := by dsimp [cotaCoefGamma]; linarith [sq_nonneg A]
  have hA2 : A^2 ≤ cotaCoefGamma A := by dsimp [cotaCoefGamma]; linarith
  have hd (x : ℝ) (hx : |x| ≤ A) : |x/N| ≤ A := by
    rw [abs_div,abs_of_pos hn0]
    exact (div_le_iff₀ hn0).mpr (hx.trans (by nlinarith only [mul_nonneg hA (sub_nonneg.mpr hn1)]))
  have ha (l : ℕ) (hl : l ≤ 3) : |a l| ≤ cotaCoefGamma A := by
    interval_cases l <;> norm_num [a,cotaCoefGamma]
    · apply (abs_add_le _ _).trans
      rw [abs_of_pos (by norm_num : (0 : ℝ)<1)]
      linarith [hd _ hF,sq_nonneg A]
    · apply (abs_add_le _ _).trans
      linarith [hd _ hg,sq_nonneg A]
    · exact hb.trans hAG
    · exact hc.trans hAG
  have hi (t : ℝ) (_ht : 0<t) (hw : |(K : ℝ)/t-1|≤δ) :
      |integrandoEstatico D t-polGamma K 3 a t| ≤
        cotaCoefGamma A*(((K : ℝ)/t-1)^4+((K : ℝ)/t-1)^2/K+1/(K : ℝ)^2) := by
    let s := (K : ℝ)/t
    have hpoly : polGamma K 3 a t = 1+V.f 1/N+(V.p+V.g/N)*(s-1)+V.b*(s-1)^2+V.c*(s-1)^3 := by
      norm_num [polGamma, a, sum_range_succ, s, N]
    rw [hpoly,integrandoEstatico,V.factor _ hw]
    have h := producto_taylor_estatico hn0 (V.cotaH s hw) (V.restoW s hw) (V.taylorH s hw) (V.taylorHf s hw)
    apply h.trans
    change A*A/N^2 + A*(s-1)^4 + A*(s-1)^2/N ≤ cotaCoefGamma A*((s-1)^4+(s-1)^2/N+1/N^2)
    calc
      _ ≤ cotaCoefGamma A/N^2 + cotaCoefGamma A*(s-1)^4 + cotaCoefGamma A*(s-1)^2/N := by
        rw [← sq A]; gcongr
      _ = _ := by ring
  have he := media_taylor_gamma K hK (integrandoEstatico D) a (V.f 1) (cotaCoefGamma A) A δ hG hδ
    (integrable_estatico D) ha (by simp [a,N]) hi V.cola
  simpa [a, V.termino, cotaMediaGamma] using he

/-- Deducción de (L*) a partir de la factorización, las cotas diagramáticas y de Taylor
y el control exterior especificados en `DatosVentanaGamma`. -/
theorem Lestrella_de_ventana_gamma
    (h : ∀ M0 γ : ℝ, 1 ≤ M0 → 0<γ → γ≤1 → ∃ K0 : ℕ, ∃ A δ : ℝ, 0≤A ∧ 0<δ ∧
      ∀ K : ℕ, K0≤K → ∀ D : Matrix (Fin K) (Fin K) ℝ, D ∈ doublyStochastic ℝ (Fin K) →
        (∀ i j, D i j ≤ M0/K) → ‖D-U K‖ ≤ 1-γ → Nonempty (DatosVentanaGamma D A δ)) : HipLestrella := by
  intro M0 γ hM hγ hγ1
  obtain ⟨k0,A,δ,hA,hδ,hvent⟩ := h M0 γ hM hγ hγ1
  let B := cotaMediaGamma A δ
  have hB : 0≤B := by dsimp [B,cotaMediaGamma,cotaCoefGamma]; positivity
  obtain ⟨k1,hk1⟩ := exists_nat_ge (2*(2*A+B))
  refine ⟨max k0 (max k1 8),2*(2*A+B)^2+B,?_⟩
  intro K hK D hst hco hgap
  obtain ⟨V⟩ := hvent K (by omega) D hst hco hgap
  have h8 : 8≤K := by omega
  have hf : |fe D| ≤ 2*A := by
    rw [V.termino]
    exact (abs_add_le _ _).trans ((add_le_add V.coeficientes.1 V.coeficientes.2.2.1).trans_eq (by ring))
  have he := media_estatica_de_ventana D h8 hA hδ V
  obtain ⟨hpos,hlog⟩ := cierre_log (N:=(K:ℝ)) (by exact_mod_cast (show 1≤K by omega)) hB
    (hk1.trans (by exact_mod_cast (show k1≤K by omega))) hf he
  rw [calE_log_media D (by omega) V.detPos hpos]
  exact hlog

end Erdos725.Articulo1
