import Erdos725Articulo1.GradosSoporte
import Erdos725Articulo1.ColasExceso

open Finset PowerSeries

namespace Erdos725.Articulo1.Diagramas

noncomputable def sumaInicial (f : PowerSeries ℝ) (N : ℕ) := ∑ m ∈ range (N+1), coeff m f
noncomputable def valorSerie (f : PowerSeries ℝ) := ∑' m : ℕ, coeff m f

theorem Mayorada.inicial {r A : ℝ} {f : PowerSeries ℝ} (h : Mayorada r f A) (hr : 1≤r) (N : ℕ) :
    |sumaInicial f N| ≤ A := calc
  _ ≤ ∑ m ∈ range (N+1), |coeff m f| := abs_sum_le_sum_abs _ _
  _ ≤ ∑ m ∈ range (N+1), pesoCoef r f m := sum_le_sum fun i _ =>
    le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hr)
  _ ≤ ∑' m, pesoCoef r f m := h.1.sum_le_tsum _ (fun _ _ => mul_nonneg (pow_nonneg (by linarith) _) (abs_nonneg _))
  _ ≤ A := h.2

set_option maxHeartbeats 800000 in
private theorem cota_traslada (v : ℕ → ℝ) (r A : ℝ) (hr : 1≤r) (N : ℕ)
    (ha : Summable (fun n => |v n|)) (hb : Summable (fun n => r^n * |v n|))
    (hA : (∑' n : ℕ, r^n * |v n|) ≤ A) : |∑' i : ℕ, v (i+(N+1))| ≤ A/r^N := by
  have hr0 : 0<r := by linarith
  have hrN := pow_pos hr0 N
  rw [le_div_iff₀ hrN,mul_comm]
  have ha' : Summable (fun i : ℕ => |v (i+(N+1))|) := (summable_nat_add_iff (N+1)).mpr ha
  have he : |∑' i : ℕ, v (i+(N+1))| ≤ ∑' i : ℕ, |v (i+(N+1))| := by
    have hn : Summable (fun i : ℕ => ‖v (i+(N+1))‖) := ha'
    exact norm_tsum_le_tsum_norm hn
  apply (mul_le_mul_of_nonneg_left he hrN.le).trans
  rw [← tsum_mul_left]
  have hb' (i : ℕ) : r^N * |v (i+(N+1))| ≤ r^(i+(N+1))*|v (i+(N+1))| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact pow_le_pow_right₀ hr (by omega)
  have hlarge : Summable (fun i : ℕ => r^(i+(N+1))*|v (i+(N+1))|) :=
    (summable_nat_add_iff (N+1)).mpr hb
  have hsmall := ha'.mul_left (r^N)
  apply (hsmall.tsum_le_tsum hb' hlarge).trans
  have htotal := hb.sum_add_tsum_nat_add (N+1)
  have hn : 0 ≤ ∑ i ∈ range (N+1), (r^i * |v i|) := sum_nonneg (fun i _ =>
    mul_nonneg (pow_nonneg hr0.le _) (abs_nonneg _))
  linarith

theorem Mayorada.resto {r A : ℝ} {f : PowerSeries ℝ} (h : Mayorada r f A) (hr : 1≤r) (N : ℕ) :
    |valorSerie f - sumaInicial f N| ≤ A / r^N := by
  have hmaj (i : ℕ) : |coeff i f| ≤ pesoCoef r f i :=
    le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hr)
  have ha : Summable (fun n => |coeff n f|) := h.1.of_nonneg_of_le (fun i => abs_nonneg _) hmaj
  have hf : Summable (fun i => coeff i f) := ha.of_abs
  have hs := hf.sum_add_tsum_nat_add (N+1)
  change sumaInicial f N + (∑' i : ℕ, coeff (i+(N+1)) f) = valorSerie f at hs
  rw [← hs,add_sub_cancel_left]
  exact cota_traslada (fun i => coeff i f) r A hr N ha h.1 h.2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem clase_exceso_cero (C : ι → ι → PowerSeries ℝ) : claseExceso C 0 = 1 := by
  have hs := suma_clase_separada C 0 0 (by decide)
  have ht := terminos_por_exceso C 0
  simp at hs ht
  rw [← hs,← ht]
  have he (l : List ι) : l.flatMap (fun _ => ([] : List ι)) = [] := by induction l <;> simp_all
  simp [terminosPares,Fin.fin_one_eq_zero,primeros_phi.1,he,wick]

theorem coef_exceso_nulo {j m : ℕ} (hj : 0<j) (hm : m≤j) (D : ι → ι → PowerSeries ℝ) :
    coeff m (claseExceso (fun a b => X * D a b) j) = 0 := by
  rw [claseExceso,map_sum]
  apply sum_eq_zero
  intro c _
  have hlen := c.length_pos_iff.mpr (show 0<2*j by omega)
  rw [map_sum]
  apply sum_eq_zero
  intro s _
  rw [terminoGrados,wick_homogeneo,show ∀ u v : PowerSeries ℝ, u*(X^(c.length+j)*v) =
    X^(c.length+j)*(u*v) from fun u v => by ring, coeff_X_pow_mul',if_neg (by omega)]

theorem inicial_por_excesos (D : ι → ι → PowerSeries ℝ) (N : ℕ) (hN : 0<N) :
    sumaInicial (serieDiagramas (univ : Finset ι).toList D) N =
      ∑ j ∈ range N, sumaInicial (claseExceso (fun a b => X*D a b) j) N := by
  let U := claseExceso (fun a b => X*D a b)
  have hr (m : ℕ) (hm : m<N+1) : coeff m (serieDiagramas (univ : Finset ι).toList D) =
      ∑ j ∈ range (N+1), coeff m (U j) := by
    rw [coef_serie_por_exceso]
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have hj' : m<j := by simpa only [mem_range,not_lt] using hj
    exact coef_exceso_nulo (by omega) hj'.le D
  unfold sumaInicial
  calc
    _ = ∑ m ∈ range (N+1), ∑ j ∈ range (N+1), coeff m (U j) :=
      sum_congr rfl (fun m hm => hr m (mem_range.mp hm))
    _ = ∑ j ∈ range (N+1), ∑ m ∈ range (N+1), coeff m (U j) := sum_comm
    _ = _ := by
      rw [sum_range_succ]
      have hz : (∑ m ∈ range (N+1), coeff m (U N))=0 :=
        sum_eq_zero (fun m hm => coef_exceso_nulo hN (Nat.le_of_lt_succ (mem_range.mp hm)) D)
      rw [hz,add_zero]

/-- Resto de F3 al separar el primer exceso y el segundo exceso truncado. -/
theorem resto_F3 (D : ι → ι → PowerSeries ℝ) (t : ℕ) {r α B : ℝ}
    (hr : 1≤r) (ha : 0≤α) (hc : Real.exp 1*((t:ℝ)+3)*α ≤ 1/2)
    (hcl : ∀ j : ℕ, 0<j → Mayorada r (claseExceso (fun a b => X*D a b) j) (((j:ℝ)*α)^j/2))
    (hw : |valorSerie (serieDiagramas (univ : Finset ι).toList D) -
      sumaInicial (serieDiagramas (univ : Finset ι).toList D) (t+3)| ≤ B) :
    let W := serieDiagramas (univ : Finset ι).toList D
    let U := claseExceso (fun a b => X*D a b)
    |valorSerie W - 1 - valorSerie (U 1) - sumaInicial (U 2) (t+3)| ≤
      B + (3*α)^3 + (α/2)/r^(t+3) := by
  let W := serieDiagramas (univ : Finset ι).toList D
  let U := claseExceso (fun a b => X*D a b)
  let z (j : ℕ) := sumaInicial (U j) (t+3)
  have hz0 : z 0=1 := by simp [z,U,clase_exceso_cero,sumaInicial,coeff_one]
  have he : sumaInicial W (t+3) = 1+z 1+z 2 + ∑ q ∈ range t, z (q+3) := by
    have he0 := inicial_por_excesos D (t+3) (by omega)
    change sumaInicial W (t+3) = ∑ j ∈ range (t+3), z j at he0
    rw [show t+3=3+t by omega,sum_range_add] at he0
    simpa [sum_range_succ,hz0,add_comm 3] using he0
  have h1 : |valorSerie (U 1)-z 1| ≤ (α/2)/r^(t+3) := by
    simpa [z,U] using (hcl 1 (by decide)).resto hr (t+3)
  have ht : |∑ q ∈ range t, z (q+3)| ≤ (3*α)^3 := calc
    _ ≤ ∑ q ∈ range t, |z (q+3)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ range t, (1/2:ℝ)*(((q:ℝ)+3)*α)^(q+3) := by
      apply sum_le_sum
      intro q _
      have hb := (hcl (q+3) (by omega)).inicial hr (t+3)
      simpa [z,U,div_eq_inv_mul] using hb
    _ ≤ _ := suma_excesos_altos ha t hc
  change |valorSerie W - 1 - valorSerie (U 1) - z 2| ≤ _
  change |valorSerie W - sumaInicial W (t+3)| ≤ B at hw
  have he' : valorSerie W - 1 - valorSerie (U 1) - z 2 =
      (valorSerie W-sumaInicial W (t+3)) + (∑ q ∈ range t, z (q+3)) - (valorSerie (U 1)-z 1) := by
    rw [he]; ring
  rw [he']
  rw [sub_eq_add_neg]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hw ht))
    ((abs_neg _).trans_le h1))

end Erdos725.Articulo1.Diagramas
