import Erdos725Articulo1.DeltaExacta
import Mathlib.Analysis.SpecialFunctions.Stirling

open Finset Filter
open scoped Topology

namespace Erdos725.Articulo1

private noncomputable def stirlingCentrado (n : ℕ) := Real.log (Stirling.stirlingSeq n)-1/(12*n:ℝ)
private noncomputable def amplitudStirling (n : ℕ) := 1/(360*(n:ℝ)^3)

/-- Las dos primeras potencias de la serie de diferencias de Stirling dan una cota
telescópica de orden cuatro con constante explícita. -/
private theorem paso_stirling_centrado (m : ℕ) :
    0≤stirlingCentrado (m+2)-stirlingCentrado (m+1) ∧
    stirlingCentrado (m+2)-stirlingCentrado (m+1)≤amplitudStirling (m+1)-amplitudStirling (m+2) := by
  let x : ℝ := (m+1 : ℕ)
  let q : ℝ := (1/(2*x+1))^2
  let f (k : ℕ) : ℝ := 1/(2*((k+1:ℕ):ℝ)+1)*q^(k+1)
  let L := Real.log (Stirling.stirlingSeq (m+1))-Real.log (Stirling.stirlingSeq (m+2))
  have hx : 0<x := by dsimp [x]; positivity
  have hq : 0≤q := sq_nonneg _
  have hq1 : q<1 := by
    dsimp only [q]; rw [one_div,inv_pow]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith : (1:ℝ)<2*x+1) (by decide : (2:ℕ)≠0))
  have hf : HasSum f L := Stirling.log_stirlingSeq_diff_hasSum m
  have hlo : q/3+q^2/5≤L := by
    have h := hf.summable.sum_le_tsum (range 2) (fun i _ => by dsimp only [f]; positivity)
    rw [hf.tsum_eq] at h
    norm_num [f,sum_range_succ] at h
    linarith only [h]
  have hup : L≤q/(3*(1-q)) := by
    have hgeo := (hasSum_geometric_of_lt_one hq hq1).mul_left (q/3)
    have hg : HasSum (fun k : ℕ => (1/3:ℝ)*q^(k+1)) (q/(3*(1-q))) := by
      convert hgeo using 1
      · ext k; rw [pow_succ]; ring
      · rw [div_mul_eq_div_div]; ring
    apply hasSum_le _ hf hg
    intro k
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq _)
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hx1 : (0:ℝ)<x+1 := by linarith
  have hpos : (0:ℝ)<2*x+1 := by linarith
  have he : q/(3*(1-q))=1/(12*x)-1/(12*(x+1)) := by
    apply (div_eq_iff (mul_pos (by norm_num) (sub_pos.mpr hq1)).ne').mpr
    dsimp [q]
    field_simp
    ring
  rw [he] at hup
  have hrest : (1/(12*x)-1/(12*(x+1)))-(q/3+q^2/5)≤1/(360*x^3)-1/(360*(x+1)^3) := by
    apply sub_nonneg.mp
    dsimp [q]; field_simp
    ring_nf
    positivity
  have heq : stirlingCentrado (m+2)-stirlingCentrado (m+1)=(1/(12*x)-1/(12*(x+1)))-L := by
    have h : ((m+2:ℕ):ℝ)=x+1 := by dsimp [x]; push_cast; ring
    dsimp only [stirlingCentrado,L]
    rw [h]
    change _-1/(12*(x+1))-(_-1/(12*x))=_
    ring
  rw [heq]
  refine ⟨by linarith only [hup],?_⟩
  have h : ((m+2:ℕ):ℝ)=x+1 := by dsimp [x]; push_cast; ring
  dsimp only [amplitudStirling]; rw [h]
  change _ ≤ 1/(360*x^3)-1/(360*(x+1)^3)
  linarith only [hrest,hlo]

/-- Resto de Stirling usado en A.9, con la constante y el signo del artículo
[ap_delta.tex:29–34]. -/
theorem resto_stirling_torre {n : ℕ} (hn : 0<n) :
    -(1/(360*(n:ℝ)^3))≤restoStirlingTorre n ∧ restoStirlingTorre n≤0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let c := Real.log (Real.sqrt Real.pi)
  have hsub : Tendsto (fun k : ℕ => ((k+1 : ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hseq := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (Real.sqrt_pos.mpr Real.pi_pos).ne').comp
    (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun k : ℕ => stirlingCentrado (k+1)) atTop (𝓝 c) := by
    have hd := (tendsto_const_nhds (x:=(1:ℝ)/12)).mul hsub
    simpa [stirlingCentrado,c,Function.comp_def,div_eq_mul_inv,mul_comm] using hseq.sub hd
  have hw : Tendsto (fun k : ℕ => amplitudStirling (k+1)) atTop (𝓝 0) := by
    simpa [amplitudStirling,div_eq_mul_inv,mul_comm] using
      (tendsto_const_nhds (x:=(1:ℝ)/360)).mul (hsub.pow 3)
  have hlo : Monotone (fun k : ℕ => stirlingCentrado (k+1)) := monotone_nat_of_le_succ fun j => by
    have h := (paso_stirling_centrado j).1; linarith
  have hhi : Antitone (fun k : ℕ => stirlingCentrado (k+1)+amplitudStirling (k+1)) := antitone_nat_of_succ_le fun j => by
    have h := (paso_stirling_centrado j).2; linarith
  have h1 : stirlingCentrado (k+1)≤c := ge_of_tendsto hlim ((eventually_ge_atTop k).mono fun _ h => hlo h)
  have h2 : c≤stirlingCentrado (k+1)+amplitudStirling (k+1) := by
    have hlim2 := hlim.add hw
    rw [add_zero] at hlim2
    exact le_of_tendsto hlim2 ((eventually_ge_atTop k).mono fun _ h => hhi h)
  have eqn : restoStirlingTorre (k+1)=stirlingCentrado (k+1)-c := by
    have hn0 : ((k+1:ℕ):ℝ)≠0 := by positivity
    have hf : ((k+1).factorial:ℝ)≠0 := by positivity
    simp only [restoStirlingTorre,normalizadorOrden,stirlingCentrado,c,Stirling.log_stirlingSeq_formula,
      Real.log_sqrt Real.pi_pos.le,Real.log_div hf (pow_ne_zero _ hn0),Real.log_pow,
      Real.log_div hn0 (Real.exp_pos _).ne',Real.log_exp]
    rw [Real.log_mul (mul_pos (by norm_num) Real.pi_pos).ne' hn0,
      Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_pos.ne',Real.log_mul (by norm_num : (2:ℝ)≠0) hn0]
    ring
  change _ ≤ restoStirlingTorre (k+1) ∧ restoStirlingTorre (k+1)≤_
  rw [eqn]
  change -amplitudStirling (k+1)≤_ ∧ _
  constructor <;> linarith

end Erdos725.Articulo1

