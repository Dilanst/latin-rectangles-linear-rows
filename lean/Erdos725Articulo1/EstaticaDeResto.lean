import Erdos725Articulo1.VentanaCompleta

open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo1

/-- El error que se estima al truncar los coeficientes de Wick en A.6. -/
def RestoEnLaClase : Prop :=
  ∀ M γ : ℝ, 1≤M → 0<γ → γ≤1 → ∃ k0 : ℕ, ∃ A : ℝ,
    ∀ K : ℕ, k0≤K → ∀ D : Matrix (Fin K) (Fin K) ℝ, D ∈ doublyStochastic ℝ (Fin K) →
    (∀ i j, D i j≤M/K) → ‖D-U K‖≤1-γ →
    ∀ σ : Fin K→ℝ,
    (∀ z : ℂ, raizEspectral σ z^2=(1-z^2 • ((D-U K)ᵀ*(D-U K)).map Complex.ofRealHom).det) →
    (∀ i, 0≤σ i ∧ σ i≤‖D-U K‖) →
    ∀ s : ℝ, |s-1|≤γ/4 → |(interpolantePolar (D-U K) σ s).re-(1+(coefFisico D s).re/K)|≤A/(K:ℝ)^2

theorem lestrella_de_resto_en_la_clase (h : RestoEnLaClase) : HipLestrella := by
  apply Lestrella_de_ventana_gamma
  intro M γ hM hγ hg
  obtain ⟨k0,R,hR⟩ := h M γ hM hγ hg
  obtain ⟨k8,hk8⟩ := exists_nat_ge (8/γ)
  refine ⟨max k0 k8,presupuestoVentana M γ R,γ/4,presupuesto_pos _ _ _,by positivity,?_⟩
  intro K hK D hd hm hgap
  have h8 : 8≤(K:ℝ)*γ := (div_le_iff₀ hγ).mp (hk8.trans (by exact_mod_cast (show k8≤K by omega)))
  have hK0 : 0<K := by
    by_contra! hh
    have he : K=0 := by omega
    norm_num [he] at h8
  obtain ⟨σ,P,Q,hPQ,hP,hQ,hs,htr⟩ := factorizacion_espectral_polar (D-U K)
  have hdet := raizEspectral_cuadrado (D-U K) P Q σ hPQ hP hQ
  exact forma_ventana_completa D hd hM hγ hg h8 hm hgap σ
    (fun i => ⟨(hs i).1,(hs i).2.trans hgap⟩)
    (htr.le.trans (margenes_centrados_traza hK0 D hd hm).2.2) hdet
    (hR K (by omega) D hd hm hgap σ hdet hs)

end Erdos725.Articulo1
