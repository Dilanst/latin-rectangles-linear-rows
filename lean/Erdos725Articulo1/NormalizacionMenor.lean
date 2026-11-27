import Erdos725Articulo1.FactoresMenor
import Erdos725Articulo1.CoefClaseGeneral

open Finset Matrix

namespace Erdos725.Articulo1

noncomputable def normalizadorOrden (n : ℕ) : ℝ := n.factorial/(n:ℝ)^n

theorem normalizador_orden_pos (n : ℕ) : 0<normalizadorOrden n := by
  cases n with
  | zero => norm_num [normalizadorOrden]
  | succ n => dsimp [normalizadorOrden]; positivity [show 0<(Nat.factorial (n+1):ℝ) by exact_mod_cast Nat.factorial_pos _]

private theorem normalizador_paso {k : ℕ} (hk : 0<k) :
    |Real.log (normalizadorOrden k)-Real.log (normalizadorOrden (k+1))-1| ≤ 1/(k:ℝ) := by
  let x : ℝ := (k+1)/(k:ℝ)
  have hk0 : 0<(k:ℝ) := by exact_mod_cast hk
  have hk1 : 0<(k:ℝ)+1 := by positivity
  have hfac : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hx : 0<x := div_pos hk1 hk0
  have he : Real.log (normalizadorOrden k)-Real.log (normalizadorOrden (k+1))=(k:ℝ)*Real.log x := by
    simp only [normalizadorOrden,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [Real.log_div hfac.ne' (pow_pos hk0 _).ne',Real.log_div (mul_pos hk1 hfac).ne' (pow_pos hk1 _).ne',
      Real.log_mul hk1.ne' hfac.ne',Real.log_pow,Real.log_pow,show Real.log x=Real.log ((k:ℝ)+1)-Real.log (k:ℝ) from
        Real.log_div hk1.ne' hk0.ne']
    push_cast; ring
  have hup := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hk0.le
  have hlo := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hk0.le
  have eh : (k:ℝ)*(x-1)=1 := by dsimp [x]; field_simp; ring
  have el : (k:ℝ)*(1-x⁻¹)=1-1/((k:ℝ)+1) := by dsimp [x]; field_simp; ring
  rw [eh] at hup
  rw [el] at hlo
  rw [he,abs_of_nonpos (by linarith)]
  linarith [one_div_le_one_div_of_le hk0 (by linarith : (k:ℝ)≤k+1)]

theorem cambio_normalizador {k K r : ℕ} (hk : 0<k) (hK : K=k+r) (hr : r≤k) :
    |Real.log (normalizadorOrden k)-Real.log (normalizadorOrden K)-r| ≤ 2*r/(K:ℝ) := by
  have hk0 : 0<(k:ℝ) := by exact_mod_cast hk
  have hs (l : ℕ) : |Real.log (normalizadorOrden k)-Real.log (normalizadorOrden (k+l))-l| ≤ l/(k:ℝ) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hh := normalizador_paso (show 0<k+l by omega)
      have he : Real.log (normalizadorOrden k)-Real.log (normalizadorOrden (k+(l+1)))-(l+1:ℕ)=
          (Real.log (normalizadorOrden k)-Real.log (normalizadorOrden (k+l))-l)+
          (Real.log (normalizadorOrden (k+l))-Real.log (normalizadorOrden ((k+l)+1))-1) := by push_cast; ring
      change |Real.log (normalizadorOrden k)-Real.log (normalizadorOrden (k+(l+1)))-(l+1:ℕ)|≤_
      rw [he]
      apply (abs_add_le _ _).trans
      have hx : 1/((k+l:ℕ):ℝ)≤1/k := one_div_le_one_div_of_le hk0 (by exact_mod_cast Nat.le_add_right k l)
      push_cast
      rw [add_div]
      exact add_le_add ih (hh.trans hx)
  rw [hK]
  apply (hs r).trans
  have ht : (0:ℝ)<(k+r:ℕ) := by exact_mod_cast (show 0<k+r by omega)
  apply (div_le_div_iff₀ hk0 ht).mpr
  have h2 : ((k+r:ℕ):ℝ)≤2*k := by exact_mod_cast (show k+r≤2*k by omega)
  nlinarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r)]

/-- Un permanente biestocástico es positivo porque un vértice de Birkhoff con coeficiente
positivo proporciona un sumando estrictamente positivo. -/
theorem permanente_biestocastico_pos {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) : 0<D.permanent := by
  obtain ⟨w,hw,hs,he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
  have hex : ∃ π, 0<w π := by
    by_contra! h
    have hle := sum_nonpos (s:=univ) (fun π _ => h π)
    linarith
  obtain ⟨π,hπ⟩ := hex
  have hrow (u : Fin n) : 0<D u (π u) := by
    have hh := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A u (π u)) he
    have hsplit : ∑ v : Equiv.Perm (Fin n), (if v u = π u then w v else 0)=D u (π u) := by
      simpa [Matrix.sum_apply,Equiv.toPEquiv_apply,mul_ite,eq_comm] using hh
    have hle := single_le_sum (f:=fun v : Equiv.Perm (Fin n) => if v u=π u then w v else 0)
      (fun v _ => by by_cases hv : v u=π u <;> simp [hv,hw]) (mem_univ π)
    simp only [if_true,hsplit] at hle
    exact hπ.trans_le hle
  apply sum_pos' (fun σ _ => prod_nonneg fun i _ => nonneg_of_mem_doublyStochastic hD) ⟨π.symm,mem_univ _,?_⟩
  apply prod_pos
  intro i _
  simpa using hrow (π.symm i)

theorem log_permanente_estatico {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) :
    let b := D-U n
    Real.log D.permanent=Real.log (normalizadorOrden n)-Real.log (1-bᵀ*b).det/2+calE D := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hfac : 0<(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hbase := (pow_pos hn0 n).ne'
  have hp := (permanente_biestocastico_pos hD).ne'
  simp only [normalizadorOrden,calE,Real.log_div hfac.ne' hbase,Real.log_div (mul_ne_zero hbase hp) hfac.ne',
    Real.log_mul hbase hp]
  ring

end Erdos725.Articulo1

