import Erdos725Articulo1.ReescalaWick
import Erdos725Articulo1.ValorExceso
import Erdos725Articulo1.MasaFormal

open Matrix Finset PowerSeries
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1.Diagramas

variable {n : ℕ}

theorem simetria_propagador_escalado (b : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (i j : Fin n ⊕ Fin n) : X*nucleoEscalado b s i j = X*nucleoEscalado b s j i := by
  have he : (bloque b)ᵀ=bloque b := by ext a c; cases a <;> cases c <;> rfl
  rw [propagador_escalado,propagador_escalado]
  congr 1
  ext k
  cases k with
  | zero => simp [covarianza_factor_formal]
  | succ k =>
    simp only [coef_covarianza]
    have ht : (bloque b^(k+1))ᵀ = bloque b^(k+1) := by rw [transpose_pow,he]
    rw [show (bloque b^(k+1)) i j = (bloque b^(k+1)) j i from congrFun (congrFun ht j) i]

theorem mayorada_propagador_escalado {Q : Matrix (Fin n) (Fin n) ℝ} (hn : 0<n)
    (hQ : Q ∈ doublyStochastic ℝ (Fin n)) {M γ r s : ℝ} (hM : 1≤M) (hγ : 0<γ)
    (he : ∀ i j, Q i j ≤ M/n) (hg : γ≤1) (hgap : ‖Q-U n‖ ≤ 1-γ)
    (hr : 0≤r) (hs : r*|s| ≤ Propagador.radio γ) (i j : Fin n ⊕ Fin n) :
    Mayorada r (X*nucleoEscalado (Q-U n) s i j) ((12*M/γ)/n) := by
  rw [propagador_escalado]
  exact (mayorada_covarianza hn hQ hM hγ he hg hgap i j).reescala hr hs

theorem mayorada_clase_escalada {Q : Matrix (Fin n) (Fin n) ℝ} (hn : 0<n)
    (hQ : Q ∈ doublyStochastic ℝ (Fin n)) {M γ r s : ℝ} (hM : 1≤M) (hγ : 0<γ)
    (he : ∀ i j, Q i j ≤ M/n) (hg : γ≤1) (hgap : ‖Q-U n‖ ≤ 1-γ)
    (hr : 0≤r) (hs : r*|s| ≤ Propagador.radio γ) (j : ℕ) (hj : 0<j) :
    let α := (192*(12*M/γ)^2*(7*Real.sqrt M/γ)^2)/n
    Mayorada r (claseExceso (fun a b => X*nucleoEscalado (Q-U n) s a b) j) (((j:ℝ)*α)^j / 2) := by
  have hd : 1≤12*M/γ := (le_div_iff₀ hγ).mpr (by linarith)
  have hM0 : 0≤M := by linarith
  have hab : 2*(12*M/γ) ≤ (7*Real.sqrt M/γ)^2 := by
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos hγ)]
    field_simp
    nlinarith [Real.sq_sqrt hM0,mul_le_mul_of_nonneg_left hg hM0]
  have hcard : Fintype.card (Fin n ⊕ Fin n)=2*n := by simp; omega
  apply (clase_mayorada hn hj hcard hr hd hab _ (mayorada_propagador_escalado hn hQ hM hγ he hg hgap hr hs)).mono
  apply le_of_eq
  congr 2
  ring

theorem Mayorada.evalua {r A : ℝ} {f : PowerSeries ℝ} (h : Mayorada r f A) (hr : 1≤r) :
    Evalua f (valorSerie f) := by
  have hi (n : ℕ) : |coeff n f| ≤ pesoCoef r f n :=
    le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hr)
  have hs : Summable (fun n => |coeff n f|) := h.1.of_nonneg_of_le (fun _ => abs_nonneg _) hi
  exact ⟨hs,hs.of_abs.hasSum⟩

private theorem evalua_X : Evalua X 1 := by
  constructor
  · simpa [coeff_X,apply_ite] using (hasSum_ite_eq (1:ℕ) (1:ℝ)).summable
  · simpa [coeff_X] using hasSum_ite_eq (1:ℕ) (1:ℝ)

private theorem reescala_C (s a : ℝ) : rescale s (C a) = C a := by
  ext n; cases n <;> simp [coeff_rescale,coeff_C]

private theorem evalua_sigma (b : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (i j : Fin n ⊕ Fin n) :
    Evalua (rescale s ((sigmaFormal b) i j)) ((s • bloque b) i j) := by
  have he : (sigmaFormal b) i j = X*C ((bloque b) i j) := by
    rw [sigmaFormal,← constanteMat_bloque]
    rfl
  rw [he,map_mul,rescale_X,reescala_C]
  simpa [Matrix.smul_apply] using ((evalua_constante s).producto evalua_X).producto (evalua_constante (bloque b i j))

/-- Valoración del propagador en s. La identidad matricial se evalúa término a término;
la convergencia absoluta de las entradas basta para recuperar la inversa real. -/
theorem evalua_propagador_escalado (b : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) {r A : ℝ} (hr : 1≤r)
    (h : ∀ i j, Mayorada r (X*nucleoEscalado b s i j) A) (i j : Fin n ⊕ Fin n) :
    Evalua (X*nucleoEscalado b s i j) (((s • bloque b) * (1+s • bloque b)⁻¹) i j) := by
  let S := sigmaFormal b
  let P := s • bloque b
  let G (a c : Fin n ⊕ Fin n) := X*nucleoEscalado b s a c
  let V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.of (fun a c => valorSerie (G a c))
  have hg (a c) : Evalua (G a c) (V a c) := (h a c).evalua hr
  have hm (a c : Fin n ⊕ Fin n) : Evalua (rescale s ((1+S) a c)) ((1+P) a c) := by
    rw [Matrix.add_apply,Matrix.add_apply,map_add]
    apply Evalua.suma _ (evalua_sigma b s a c)
    have hc : ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) Serie) a c) =
        C ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) a c) := by
      by_cases hac : a=c <;> simp [Matrix.one_apply,hac]
    rw [hc,reescala_C]
    exact evalua_constante _
  have he (a c : Fin n ⊕ Fin n) :
      (∑ u, G a u * rescale s ((1+S) u c)) = rescale s (S a c) := by
    have hmat : S*(1+S)⁻¹ * (1+S) = S := by
      rw [Matrix.mul_assoc,nonsing_inv_mul _ (unidad_formal b),Matrix.mul_one]
    have hh := congrArg (fun B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) Serie => rescale s (B a c)) hmat
    change rescale s (∑ u, (S*(1+S)⁻¹) a u * (1+S) u c) = _ at hh
    rw [map_sum] at hh
    simp only [map_mul] at hh
    simpa only [G,propagador_escalado,S] using hh
  have hVP : V*(1+P) = P := by
    ext a c
    have hh := evalua_suma univ _ _ (fun u _ => (hg a u).producto (hm u c))
    rw [he] at hh
    exact hh.2.unique (evalua_sigma b s a c).2
  have hinv : (1-V)*(1+P)=1 := by rw [sub_mul,one_mul,hVP]; abel
  have hright := mul_eq_one_comm.mp hinv
  have hV : V = P*(1+P)⁻¹ := calc
    _ = (V*(1+P))*(1-V) := by rw [Matrix.mul_assoc,hright,Matrix.mul_one]
    _ = _ := by rw [hVP,inv_eq_left_inv hinv]
  have hh := hg i j
  rw [hV] at hh
  exact hh

end Erdos725.Articulo1.Diagramas
