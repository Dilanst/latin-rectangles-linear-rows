import Erdos725Articulo1.MenorLinealGreen

open Finset Matrix
namespace Erdos725.Articulo1

private theorem masa_linea_uno {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ} (hp : p∈doublyStochastic ℝ (Fin n))
    (i : LineaT n) : ∑ j, masaBloque p i j=1 := by
  obtain ⟨_,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hp
  cases i <;> simp [masaBloque,Fintype.sum_sum_type,hr,hc]

private theorem datos_lineas_pesos {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ} (hp : p∈doublyStochastic ℝ (Fin n))
    {u : ℝ} (hu : 0≤u) (hm : ∀ i j, p i j≤u) (hs : u≤1/8) :
    let B := masaBloque (p.map pesoTorre)
    let A := masaBloque p
    (∀ i j, |B i j-A i j|≤2*u*A i j) ∧ (∀ i j, |B i j|≤2*u) ∧
      (∀ i, |(∑ j, B i j)-1|≤2*u) := by
  have hpos := (mem_doublyStochastic_iff_sum.mp hp).1
  let B := masaBloque (p.map pesoTorre)
  let A := masaBloque p
  have hd (i j : LineaT n) : |B i j-A i j|≤2*u*A i j := by
    cases i <;> cases j <;> first | exact diferencia_peso_insercion (hpos _ _) (hm _ _) hs | simp [A,B,masaBloque]
  have hwt (i j) : |pesoTorre (p i j)|≤2*u := by
    have h := abs_sub_le (pesoTorre (p i j)) (p i j) 0
    simp only [sub_zero,abs_of_nonneg (hpos i j)] at h
    nlinarith only [h,diferencia_peso_insercion (hpos i j) (hm i j) hs,hm i j,
      mul_nonneg (hpos i j) (show 0≤1-2*u by linarith)]
  refine ⟨hd,?_,?_⟩
  · intro i j
    cases i <;> cases j <;> first | exact hwt _ _ | simp [masaBloque,hu]
  · intro i
    rw [← masa_linea_uno hp i,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun j _ => hd i j)).trans
    rw [← mul_sum,show ∑ j, A i j=1 from masa_linea_uno hp i,mul_one]

noncomputable def normaGreenClase (C γ : ℝ) := 1+2*constanteGreen C γ

/-- Inverso aproximado de las ecuaciones lineales del menor con la brecha estacionaria
del padre. La restricción del Green del padre funciona para cualesquiera dos índices eliminados. -/
theorem inversa_menor_estacionario {k : ℕ} (hk : 0<k) {p : Matrix (Fin (k+1)) (Fin (k+1)) ℝ}
    (hp : p∈doublyStochastic ℝ (Fin (k+1))) (f g : Fin k ↪ Fin (k+1))
    {C γ : ℝ} (hC : 0≤C) (hγ : 0<γ) (hsize : 8*C≤(k+1:ℕ)) (hm : ∀ i j, p i j≤C/(k+1:ℕ))
    (hgap : ∀ z, γ*(∑ i, z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) :
    let J := jacobianoMargenes (masaBloque (p.submatrix f g))
    let H := normaGreenClase C γ
    ∃ T : Matrix (LineaT k) (LineaT k) ℝ, (∀ i, ∑ j, |T i j|≤H) ∧
      (∀ i, ∑ j, |(1-J*T) i j| ≤ ((9*C+2)/(k+1:ℕ))*H) := by
  let N := ((k+1:ℕ):ℝ)
  have hN : 0<N := by dsimp [N]; positivity
  have hk0 : 0<(k:ℝ) := by exact_mod_cast hk
  let u := C/N
  have hu : 0≤u := div_nonneg hC hN.le
  let d := constanteGreen C γ
  have hd : 0≤d := by dsimp [d,constanteGreen]; positivity
  let H := normaGreenClase C γ
  have hH : 0≤H := by change 0≤1+2*d; positivity
  let e := f.sumMap g
  let P := masaBloque (p.submatrix f g)
  let B := masaBloque (p.map pesoTorre)
  let A := hessianoAjustado (p.map pesoTorre)
  let G := greenTorre p
  have hG := green_torre_entrada (Nat.zero_lt_succ k) hp hC hγ hsize hm hgap
  have hnorm (i : LineaT (k+1)) : ∑ j, |G i j|≤H := by
    calc
      _ ≤ ∑ j, ((if i=j then 1 else 0)+d/N) := by
        apply sum_le_sum
        intro j _
        have hh := abs_sub_le (G i j) ((1: Matrix (LineaT (k+1)) _ ℝ) i j) 0
        simp only [sub_zero] at hh
        by_cases heq : i=j <;> simpa [Matrix.one_apply,heq,add_comm,G,d,N] using hh.trans
          (add_le_add (hG i j) le_rfl)
      _ = _ := by simp [H,normaGreenClase,LineaT,sum_add_distrib,Fintype.card_sum,N,d]; field_simp; ring
  have hVG : A*G=1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_hessiano_pos_de_brecha _ hγ hgap).ne')
  have hweight := datos_lineas_pesos hp hu hm ((div_le_iff₀ hN).mpr (by dsimp only [N] at *; linarith))
  obtain ⟨hPd,hPs,hdef⟩ := margenes_iniciales (r:=1) rfl f g hp hm
  have hdef' (i) : |defectoLinea P i|≤u := by simpa [u,N,P] using hdef i
  have hP (i j) : P i j=masaBloque p (e i) (e j) := by cases i <;> cases j <;> rfl
  have hs (i : LineaT k) : signoLinea (e i)=signoLinea i := by cases i <;> rfl
  have hab {n : ℕ} (i : LineaT n) : |signoLinea i|=1 := by cases i <;> norm_num [signoLinea]
  have hpr (i j) : |mediaSignada k i j-mediaSignada (k+1) (e i) (e j)|=1/(2*k)-1/(2*N) := by
    change |signoLinea i*signoLinea j/(2*k)-signoLinea (e i)*signoLinea (e j)/(2*N)|=_
    rw [hs,hs,show signoLinea i*signoLinea j/(2*k)-signoLinea i*signoLinea j/(2*N)=
      signoLinea i*signoLinea j*(1/(2*k)-1/(2*N)) by ring,abs_mul,abs_mul,hab,hab,one_mul,one_mul,
      abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by dsimp [N]; push_cast; linarith)))]
  have hdiff (i : LineaT k) : ∑ j, |jacobianoMargenes P i j-A (e i) (e j)|≤5*u+1/N := by
    let D := defectoLinea P i+1-(∑ j, B (e i) j)
    have hD : |D|≤3*u := by
      rw [show D=defectoLinea P i-((∑ j, B (e i) j)-1) by dsimp [D]; ring]
      exact (abs_sub _ _).trans (by linarith only [hdef' i,hweight.2.2 (e i)])
    have heq (j) : jacobianoMargenes P i j-A (e i) (e j) =
        (if i=j then D else 0)+(P i j-B (e i) (e j))+(mediaSignada k i j-mediaSignada (k+1) (e i) (e j)) := by
      by_cases hi : i=j <;> simp [jacobianoMargenes,A,B,D,hessianoAjustado,e.injective.eq_iff,hi] <;> ring
    calc
      _ ≤ ∑ j, ((if i=j then |D| else 0)+2*u*P i j+(1/(2*k)-1/(2*N))) := by
        apply sum_le_sum
        intro j _
        rw [heq,← hpr]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
        · split <;> simp_all only [abs_zero,le_rfl]
        · rw [abs_sub_comm,hP]; exact hweight.1 _ _
      _ = |D|+2*u*(∑ j, P i j)+1/N := by
        simp [sum_add_distrib,← mul_sum,LineaT,Fintype.card_sum,N]; field_simp; ring
      _ ≤ _ := by nlinarith only [hD,mul_le_mul_of_nonneg_left (hPs i) (show 0≤2*u by positivity)]
  have hrest (i) : ∑ j ∈ (univ.map e)ᶜ, |A (e i) j|≤4*u+1/N := by
    have hc : (univ.map e)ᶜ.card=2 := by simp [card_compl,Fintype.card_sum]; omega
    calc
      _ ≤ ∑ _j ∈ (univ.map e)ᶜ, (2*u+1/(2*N)) := by
        apply sum_le_sum
        intro j hj
        have hh : e i≠j := by rintro rfl; exact mem_compl.mp hj (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
        simp only [A,hessianoAjustado,Matrix.add_apply,diagonal_apply,if_neg hh,zero_add]
        refine (abs_add_le _ _).trans (add_le_add (hweight.2.1 _ _) ?_)
        simp only [mediaSignada,Matrix.of_apply,abs_div,abs_mul,hab,one_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
          show |((k+1:ℕ):ℝ)|=N from abs_of_pos hN,le_rfl]
      _ = _ := by simp [hc]; ring
  refine ⟨G.submatrix e e,?_,?_⟩
  · intro i
    have hz := sum_le_univ_sum_of_nonneg (s:=univ.map e) (fun j => abs_nonneg (G (e i) j))
    simpa using hz.trans (hnorm (e i))
  · intro i
    exact (defecto_inversa_menor e A G _ hVG hH hnorm hdiff hrest i).trans_eq (by dsimp [u,N,H]; ring)

end Erdos725.Articulo1
