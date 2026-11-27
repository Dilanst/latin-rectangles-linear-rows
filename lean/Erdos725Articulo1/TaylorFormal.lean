import Erdos725Articulo1.InterpolanteCauchy

open PowerSeries Finset

namespace Erdos725.Articulo1

/-- Serie formal de las derivadas complejas en el origen. -/
noncomputable def taylorFormal (f : ℂ→ℂ) : PowerSeries ℂ := PowerSeries.mk (coefInterpolante f)

@[simp] theorem coef_taylorFormal (f : ℂ→ℂ) (n : ℕ) :
    coeff n (taylorFormal f)=coefInterpolante f n := coeff_mk _ _

theorem multiplicacion_taylorFormal {f g : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorFormal (fun z => f z*g z)=taylorFormal f*taylorFormal g := by
  ext n
  rw [coef_taylorFormal,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i (taylorFormal f)*coeff j (taylorFormal g)) n]
  simp only [coef_taylorFormal,coefInterpolante,iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,sum_div]
  apply sum_congr rfl
  intro i hi
  have hil : i≤n := by have := mem_range.mp hi; omega
  have hx : (n.choose i:ℂ)*i.factorial*(n-i).factorial=n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hil
  have hni : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hi0 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hd0 : ((n-i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-i)
  field_simp
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0 * hx

theorem suma_taylorFormal {f g : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorFormal (fun z => f z+g z)=taylorFormal f+taylorFormal g := by
  ext n
  simp only [map_add,coef_taylorFormal,coefInterpolante,iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,add_div]

theorem constante_taylorFormal (c : ℂ) : taylorFormal (fun _ => c)=C c := by
  ext n
  cases n <;> simp [coefInterpolante,iteratedDeriv_const]

theorem potencia_taylorFormal (d : ℕ) : taylorFormal (fun z => z^d) = X^d := by
  ext n
  rw [coef_taylorFormal,coefInterpolante,iteratedDeriv_fun_pow_zero,coeff_X_pow]
  by_cases h : n=d <;> simp [h,Nat.factorial_ne_zero]

theorem polinomio_taylorFormal (p : Polynomial ℂ) :
    taylorFormal (fun z => p.eval z) = (p : PowerSeries ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,Polynomial.coe_add]
    rw [suma_taylorFormal (p.differentiable.analyticAt _) (q.differentiable.analyticAt _),hp,hq]
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    rw [multiplicacion_taylorFormal analyticAt_const (by fun_prop),constante_taylorFormal,potencia_taylorFormal]
    ext j
    rw [coeff_C_mul_X_pow,Polynomial.coe_monomial,coeff_monomial]

end Erdos725.Articulo1
