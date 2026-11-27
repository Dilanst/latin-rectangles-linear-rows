import Erdos725Articulo1.Incidencia
import Erdos725Articulo1.InsercionCasillas

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Ecuaciones estacionarias de torres, con pesos nulos permitidos fuera del soporte
[ap_punto.tex:2–22]. -/
def PuntoTorre {n : ℕ} (w p : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  p ∈ doublyStochastic ℝ (Fin n) ∧ (∀ i j, p i j<1/2) ∧
    ∃ z y : Fin n → ℝ, ∀ i j, p i j*(1-p i j) = w i j*Real.exp (z i+y j)

noncomputable def pesoTorre (p : ℝ) := p*(1-p)/(1-2*p)

/-- La rama pequeña de las ecuaciones estacionarias determina una sola matriz. -/
theorem punto_torre_unico {n : ℕ} {w p q : Matrix (Fin n) (Fin n) ℝ}
    (hp : PuntoTorre w p) (hq : PuntoTorre w q) : p=q := by
  obtain ⟨hp,hpl,z,y,hep⟩ := hp
  obtain ⟨hq,hql,u,v,heq⟩ := hq
  obtain ⟨hp0,hpr,hpc⟩ := mem_doublyStochastic_iff_sum.mp hp
  obtain ⟨_,hqr,hqc⟩ := mem_doublyStochastic_iff_sum.mp hq
  let a (i : Fin n) := u i-z i
  let b (j : Fin n) := v j-y j
  have he (i j : Fin n) : q i j*(1-q i j)=Real.exp (a i+b j)*(p i j*(1-p i j)) := by
    rw [heq,hep,mul_left_comm,← Real.exp_add,show a i+b j+(z i+y j)=u i+v j by dsimp [a,b]; ring]
  have hid (i j : Fin n) : (q i j-p i j)*(1-q i j-p i j)=
      (Real.exp (a i+b j)-1)*(p i j*(1-p i j)) := by nlinarith only [he i j]
  have hden (i j : Fin n) : 0<1-q i j-p i j := by linarith [hpl i j,hql i j]
  let S (i j : Fin n) := (q i j-p i j)*(a i+b j)
  have hpos (i j : Fin n) : 0≤S i j := by
    have hprob : 0≤p i j*(1-p i j) := mul_nonneg (hp0 _ _) (by linarith [hpl i j])
    have hsign : 0≤(Real.exp (a i+b j)-1)*(a i+b j) := by
      rcases le_total 0 (a i+b j) with h|h
      · exact mul_nonneg (sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr h)) h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by simpa using Real.exp_le_exp.mpr h)) h
    apply nonneg_of_mul_nonneg_left (b:=1-q i j-p i j) _ (hden i j)
    dsimp only [S]
    rw [mul_right_comm, hid, mul_right_comm]
    exact mul_nonneg hsign hprob
  have hz : ∑ i, ∑ j, S i j=0 := by
    have hr (i : Fin n) : ∑ j, (q i j-p i j)*a i=0 := by rw [← sum_mul,sum_sub_distrib,hqr,hpr,sub_self,zero_mul]
    have hc (j : Fin n) : ∑ i, (q i j-p i j)*b j=0 := by rw [← sum_mul,sum_sub_distrib,hqc,hpc,sub_self,zero_mul]
    simp only [S,mul_add,sum_add_distrib,hr,zero_add]
    rw [sum_comm]; simp only [hc,sum_const_zero]
  ext i j
  have hr := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => hpos i j))).mp hz i (mem_univ _)
  have hh := (sum_eq_zero_iff_of_nonneg (fun j _ => hpos i j)).mp hr j (mem_univ _)
  rcases mul_eq_zero.mp hh with h|h
  · exact (sub_eq_zero.mp h).symm
  · have hid' := hid i j
    rw [h,Real.exp_zero,sub_self,zero_mul] at hid'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hid').resolve_right (hden i j).ne')).symm

theorem pesos_torre_ge {p : ℝ} (h : p<1/2) : p≤pesoTorre p := by
  unfold pesoTorre
  apply (le_div_iff₀ (by linarith : 0<1-2*p)).mpr
  nlinarith [sq_nonneg p]

theorem regular_biestocastica {n ℓ : ℕ} (M : Fin n → Fin n → Prop) [DecidableRel M] (hl : 0<ℓ)
    (hr : ∀ i, (univ.filter (M i)).card=ℓ) (hc : ∀ j, (univ.filter (fun i => M i j)).card=ℓ) :
    (1/(ℓ:ℝ)) • matriz M ∈ doublyStochastic ℝ (Fin n) := by
  have hl0 : (ℓ:ℝ)≠0 := by exact_mod_cast hl.ne'
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨fun i j => ?_,fun i => ?_,fun j => ?_⟩
  · simp only [Matrix.smul_apply,smul_eq_mul,matriz,Matrix.of_apply]; split <;> positivity
  · simp [Matrix.smul_apply,smul_eq_mul,matriz,← sum_filter,hr,hl0]
  · simp [Matrix.smul_apply,smul_eq_mul,matriz,← sum_filter,hc,hl0]

/-- El punto estacionario regular y la hipótesis espectral de inserción
[casillas.tex:21–39]. -/
theorem punto_torre_regular {n ℓ : ℕ} (M : Fin n → Fin n → Prop) [DecidableRel M] (hl : 3≤ℓ)
    {M₀ γ : ℝ} (hcl : MascaraRegularClase M ℓ M₀ γ) :
    let p := (1/(ℓ:ℝ)) • matriz M
    PuntoTorre (matriz M) p ∧ (∀ q, PuntoTorre (matriz M) q → q=p) ∧
      (∀ i j, p i j ≤ M₀/n) ∧
      (∀ z : Fin n ⊕ Fin n → ℝ, γ*(∑ i, z i^2) ≤ formaLineas (hessianoAjustado (p.map pesoTorre)) z) := by
  let p := (1/(ℓ:ℝ)) • matriz M
  let t := 1/(ℓ:ℝ)
  have hlR : (3:ℝ)≤ℓ := by exact_mod_cast hl
  have hlpos : 0<(ℓ:ℝ) := by linarith
  have hpos : 0<t := by dsimp [t]; positivity
  have hsmall : t<1/2 := by dsimp [t]; rw [div_lt_div_iff₀ hlpos (by norm_num : (0:ℝ)<2)]; linarith
  have hp := regular_biestocastica M (by omega) hcl.1 hcl.2.1
  have he (i j : Fin n) : p i j = if M i j then t else 0 := by simp [p,t,matriz,mul_ite]
  have hs (i j : Fin n) : p i j<1/2 := by rw [he]; split <;> linarith
  have hpT : PuntoTorre (matriz M) p := by
    refine ⟨hp,hs,fun _ => Real.log (t*(1-t)),fun _ => 0,?_⟩
    intro i j
    rw [he,add_zero,Real.exp_log (mul_pos hpos (by linarith))]
    by_cases h : M i j <;> simp [matriz,h]
  refine ⟨hpT,fun q hq => punto_torre_unico hq hpT,?_,?_⟩
  · intro i j
    have hn : 0<(n:ℝ) := by exact_mod_cast (Fin.pos i)
    have hmax : t≤M₀/n := (le_div_iff₀ hn).mpr (by
      simpa only [t,one_div,div_eq_mul_inv,mul_comm,mul_one] using hcl.2.2.1)
    rw [show ((1/(ℓ:ℝ)) • matriz M) i j = if M i j then t else 0 from he i j]
    split <;> linarith
  · intro z
    have hres := brecha_hessiano_por_pesos hp hcl.2.2.2 (a:=1) (by norm_num) le_rfl
      (T:=p.map pesoTorre) (fun i j => by simp only [one_mul,Matrix.map_apply]; exact pesos_torre_ge (hs i j)) z
    simpa only [one_mul] using hres

end Erdos725.Articulo1

