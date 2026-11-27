import Erdos725Articulo1.F2Analitica

open Finset Matrix PowerSeries
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1.Diagramas

variable {K : ℕ}

noncomputable def terminoInterpolante (b : Matrix (Fin K) (Fin K) ℝ) (s : ℝ) (m : ℕ) :=
  s^m*coeff m (wickFormal b)

theorem cola_analitica_diagramas (D : Matrix (Fin K) (Fin K) ℝ) (hK : 0<K)
    (hD : D ∈ doublyStochastic ℝ (Fin K)) {M γ : ℝ} (hγ : 0<γ)
    (h : ∀ i j, D i j≤M/K) (hg : ‖D-U K‖≤1-γ) :
    ∃ σ : Fin K→ℝ, (∀z, raizEspectral σ z^2=(1-z^2 • ((D-U K)ᵀ*(D-U K)).map Complex.ofRealHom).det) ∧
      ∀ s : ℝ, 0<s → s≤1+γ/4 →
        let H := Real.exp (cotaEspectralCola M γ*Real.sqrt K + (Propagador.radio γ)^2*M/2)
        HasSum (fun m => (terminoInterpolante (D-U K) s m : ℂ)) (interpolantePolar (D-U K) σ s) ∧
        (∀ m, |terminoInterpolante (D-U K) s m| ≤ H/(1+γ/4)^m) ∧
        ∀ N, (∑' j : ℕ, |terminoInterpolante (D-U K) s (N+1+j)|) ≤ (4/γ)*(H/(1+γ/4)^N) := by
  obtain ⟨σ,hroot,_,hC⟩ := interpolante_clase_disco D hK hD hγ h hg
  have hn : (K:ℝ)≠0 := by exact_mod_cast hK.ne'
  obtain ⟨_,hf,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
  have hr (i) : ∑ j, (D-U K) i j=0 := by simp [U,sum_sub_distrib,hf,hn]
  have hv (j) : ∑ i, (D-U K) i j=0 := by simp [U,sum_sub_distrib,hc,hn]
  refine ⟨σ,hroot,?_⟩
  intro s hs hs1
  obtain ⟨hS,hB,hT⟩ := hC s hs hs1
  have he (m : ℕ) : coefInterpolante (fun t : ℂ => interpolantePolar (D-U K) σ (s*t)) m =
      (terminoInterpolante (D-U K) s m : ℂ) := by
    rw [F2_coeficientes_analiticos _ σ hroot hr hv]
    simp [terminoInterpolante]
  simp only [he,Complex.norm_real,Real.norm_eq_abs,mul_one] at hS hB hT
  exact ⟨hS.congr_fun (fun m => (he m).symm),hB,hT⟩

end Erdos725.Articulo1.Diagramas
