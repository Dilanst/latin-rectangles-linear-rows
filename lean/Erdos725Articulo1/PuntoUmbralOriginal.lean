import Erdos725Articulo1.RecuperacionNewton
import Erdos725Articulo1.SalidaNewton

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

/-- Lema A.8 para el escalado biestocástico, con el umbral y las tres cotas de ap_punto.tex. -/
theorem punto_newton_umbral_original {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D∈doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1)
    (hu : ∀i j, D i j≤M/n) (hgap : ‖D-U n‖≤1-γ) :
    let H := 1+(1+(3/2)*Real.sqrt M)/γ
    max (11*H^2*M) (34*H*M)≤n →
      ∃ p : Matrix (Fin n) (Fin n) ℝ, PuntoTorre D p ∧ (∀q, PuntoTorre D q → q=p) ∧
        (∀i j, p i j≤3*M/(2*n)) ∧
        (∀i j, |p i j-D i j|≤D i j*(7*H*M/n)) ∧
        (∀z, (88/100)*γ*(∑i,z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) := by
  let H := 1+(1+(3/2)*Real.sqrt M)/γ
  let ε := M/(n:ℝ)
  let R := (206/100)*H*ε
  let a := fun x => pendienteNewton x 0
  let P := masaBloque D
  let w := D.map a
  let J := hessianoAjustado w
  dsimp only
  intro hsize
  obtain ⟨hH,he,he1,h11,hR⟩ := parametros_newton_original hn hM hγ hg hsize
  change 7/2≤H at hH
  change 0≤ε at he
  change ε≤1/119 at he1
  change R≤1/16 at hR
  have hH0 : 0<H := by linarith
  have hR0 : 0≤R := by dsimp [R]; positivity
  have hR2 : 2*R≤1/8 := by linarith
  have ha0 : a 0=0 := by simp [a,pendienteNewton]
  obtain ⟨hpos,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
  have hp (i j : Fin n ⊕ Fin n) : 0≤P i j := by cases i <;> cases j <;> first | exact hpos _ _ | exact le_rfl
  have huP (i j : Fin n ⊕ Fin n) : P i j≤ε := by cases i <;> cases j <;> first | exact hu _ _ | exact he
  have hrow (i : Fin n ⊕ Fin n) : ∑j,P i j=1 := by cases i <;> simp [P,masaBloque,Fintype.sum_sum_type,hr,hc]
  have hcent (i j) := pesos_centro_newton (hp i j) ((huP i j).trans he1)
  have hlow (i j) : P i j ≤ masaBloque w i j := by rw [bloque_pesos_newton D a ha0]; exact (hcent _ _).2.1
  have hhigh (i j) : masaBloque w i j≤(102/100)*P i j := by rw [bloque_pesos_newton D a ha0]; exact (hcent _ _).2.2
  have hw (i j) : 0≤ masaBloque w i j ∧ masaBloque w i j≤(102/100)*M/n :=
    ⟨(hp i j).trans (hlow _ _),(hhigh _ _).trans ((mul_le_mul_of_nonneg_left (huP i j) (by norm_num : (0:ℝ)≤102/100)).trans_eq (by ring))⟩
  have hmass (i) : 1≤∑j,masaBloque w i j ∧ (∑j,masaBloque w i j)≤102/100 := by
    constructor
    · exact (hrow i).symm.le.trans (sum_le_sum fun j _ => hlow i j)
    · exact (sum_le_sum (fun j _ => hhigh i j)).trans_eq (by rw [← mul_sum,hrow,mul_one])
  have hbre (z) : γ*(∑ i,z i^2)≤formaLineas J z := by
    have h := brecha_hessiano_por_pesos (T:=w) hD hgap (a:=1) (by norm_num) (le_refl 1)
      (fun i j => by simpa only [one_mul] using hlow (.inl i) (.inr j)) z
    simpa only [one_mul] using h
  have hInv (y) : ‖J⁻¹*ᵥy‖≤H*‖y‖ := norma_newton_torre hn w hM hγ hbre hw hmass y
  obtain ⟨hN,hL⟩ := cotas_resto_lineas P a hR0 he hp huP hrow
    (fun _ hx hxe => (pesos_centro_newton hx (hxe.trans he1)).1)
    (fun _ _ hx hxe hs => resto_cuadratico_newton hx (hxe.trans he1) (hs.trans hR2))
    (fun _ _ _ hx hxe hs ht => resto_diferencias_newton hx (hxe.trans he1) hs ht hR2)
  have hdet : IsUnit J.det := isUnit_iff_ne_zero.mpr (det_hessiano_pos_de_brecha w hγ hbre).ne'
  obtain ⟨z,hz,hfix⟩ := newton_radio_original J (restoLineaNewton P a) hH0 he h11 hdet hInv hN hL
  let s := fun i j => z (.inl i)+z (.inr j)
  let p := Matrix.of (fun i j => raizTorre (D i j*Real.exp (s i j)))
  have hs (i j) : |s i j|≤2*R := (abs_add_le ..).trans (by
    change ‖z‖≤R at hz
    linarith [show |z (.inl i)|≤‖z‖ from norm_le_pi_norm z _,show |z (.inr j)|≤‖z‖ from norm_le_pi_norm z _])
  have hpoint : PuntoTorre D p := matriz_raiz_de_newton hn D hD a ha0 z hfix
    (fun i j => pequeno_newton_final (hpos _ _) ((hu _ _).trans he1) ((hs i j).trans hR2))
  refine ⟨p,hpoint,fun q hq => punto_torre_unico hq hpoint,?_,?_,?_⟩
  · intro i j
    have h := (cotas_newton_raiz (hpos i j) ((hu _ _).trans he1) ((hs i j).trans hR2)).1
    exact h.trans ((mul_le_mul_of_nonneg_left (hu i j) (by norm_num : (0:ℝ)≤3/2)).trans_eq (by ring))
  · intro i j
    have hh : |s i j|≤(412/100)*H*ε := (hs i j).trans_eq (by dsimp [R]; ring)
    exact (diferencia_final_newton (hpos i j) (hu i j) he1 (by linarith : 1≤H) ((hs i j).trans hR2) hh).trans_eq
      (by dsimp only [ε,H]; ring)
  · exact brecha_hessiano_por_pesos hD hgap (by norm_num) (by norm_num)
      (fun i j => peso_final_newton (hpos i j) ((hu _ _).trans he1) ((hs i j).trans hR2))

/-- Forma para una máscara de pesos arbitrarios y su escalado positivo. La cota relativa se
enuncia en cada casilla de su soporte. -/
theorem lema_A8_mascara {n : ℕ} (hn : 0<n) {w D : Matrix (Fin n) (Fin n) ℝ}
    (x y : Fin n→ℝ) (hesc : ∀i j,D i j=w i j*Real.exp (x i+y j))
    (hD : D∈doublyStochastic ℝ (Fin n)) {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1)
    (hu : ∀i j, D i j≤M/n) (hgap : ‖D-U n‖≤1-γ) :
    let H := 1+(1+(3/2)*Real.sqrt M)/γ
    max (11*H^2*M) (34*H*M)≤n →
      ∃ p : Matrix (Fin n) (Fin n) ℝ, PuntoTorre w p ∧ (∀q, PuntoTorre w q → q=p) ∧
        (∀i j, p i j≤3*M/(2*n)) ∧
        (∀i j, 0<w i j → 0<p i j ∧ |p i j/D i j-1|≤7*H*M/n) ∧
        (∀z, (88/100)*γ*(∑i,z i^2)≤formaLineas (hessianoAjustado (p.map pesoTorre)) z) := by
  dsimp only
  intro hsize
  obtain ⟨p,hp,_,hu',hr,hb⟩ := punto_newton_umbral_original hn hD hM hγ hg hu hgap hsize
  have hw := punto_torre_de_escalado x y hesc hp
  refine ⟨p,hw,fun q hq => punto_torre_unico hq hw,hu',?_,hb⟩
  obtain ⟨_,_,z,t,hstat⟩ := hw
  intro i j hij
  have hpos : 0<D i j := by rw [hesc]; exact mul_pos hij (Real.exp_pos _)
  have hp0 := hstat i j
  have hpr : 0<p i j*(1-p i j) := hp0 ▸ mul_pos hij (Real.exp_pos _)
  refine ⟨pos_of_mul_pos_left hpr (by linarith [hp.2.1 i j]),?_⟩
  rw [show p i j/D i j-1=(p i j-D i j)/D i j by field_simp,abs_div,abs_of_pos hpos,div_le_iff₀ hpos,mul_comm]
  exact hr i j

/-- Comparación con el umbral de inserción una vez que H≤K de la clase. -/
theorem umbral_newton_menor_insercion {H K M : ℝ} (hH : 0<H) (hM : 0<M) (h : H≤K) :
    max (11*H^2*M) (34*H*M) < max (31*K^2*M) (45*K*M) := by
  have hK : 0<K := hH.trans_le h
  apply max_lt_iff.mpr
  constructor
  · apply lt_of_lt_of_le _ (le_max_left _ _)
    have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH.le h 2) hM.le
    nlinarith only [hs,mul_pos (sq_pos_of_pos hK) hM]
  · apply lt_of_lt_of_le _ (le_max_right _ _)
    nlinarith only [mul_le_mul_of_nonneg_right h hM.le,mul_pos hK hM]

end Erdos725.Articulo1
