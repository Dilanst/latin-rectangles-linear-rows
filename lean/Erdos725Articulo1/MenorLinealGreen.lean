import Erdos725Articulo1.WardMargenes

open Finset Matrix
namespace Erdos725.Articulo1

noncomputable def aproximacionMenorGreen {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin n × Fin n) (i j : Fin n) := p i j*(1-greenCasillas p (i,j) e)

theorem diferencia_peso_insercion {x u : ℝ} (hx : 0≤x) (hu : x≤u) (hs : u≤1/8) :
    |pesoTorre x-x|≤2*u*x := by
  have hd : 0<1-2*x := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr (pesos_torre_ge (by linarith))),pesoTorre,div_sub',div_le_iff₀ hd]
  · nlinarith only [mul_le_mul_of_nonneg_right hu hx,mul_nonneg (mul_nonneg (hx.trans hu) hx)
      (show 0≤1-4*x by linarith)]
  · exact hd.ne'

private theorem error_margen_green {n : ℕ} (a τ G : Fin n → ℝ) (c : Fin n) {u v : ℝ}
    (hu : 0≤u) (hv : 0≤v) (hu1 : u≤1/8) (ha : ∀ j, 0≤a j) (ham : ∀ j, a j≤u)
    (hτ : ∀ j, |τ j-a j|≤2*u*a j) (hrow : ∑ j, a j=1) (hw : ∑ j, τ j*G j=0)
    (h0 : |G c-1|≤4*v) (h1 : ∀ j, j≠c → |G j|≤4*v) :
    |(∑ j ∈ univ.erase c, a j*(1-G j))-1|≤2*u^2+16*u*v := by
  let I := (univ : Finset (Fin n)).erase c
  have hf (x : Fin n → ℝ) : ∑ j ∈ I, x j + x c = ∑ j, x j := sum_erase_add _ _ (mem_univ _)
  have hs := hf a
  rw [hrow] at hs
  have ht := hf (fun j => τ j*G j)
  rw [hw] at ht
  have hd : (∑ j ∈ I, a j*(1-G j))-1 =
      (τ c-a c)+τ c*(G c-1)+(∑ j ∈ I, (τ j-a j)*G j) := by
    simp only [mul_sub,mul_one,sub_mul,sum_sub_distrib]
    linarith only [hs,ht]
  have hτc : |τ c|≤2*u := by
    have hh := (abs_sub_le (τ c) (a c) 0)
    simp only [sub_zero,abs_of_nonneg (ha c)] at hh
    nlinarith only [hh,hτ c,ham c,mul_nonneg (ha c) (show 0≤1-2*u by linarith)]
  have hsum : |∑ j ∈ I, (τ j-a j)*G j|≤8*u*v := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j ∈ I, a j*(8*u*v) := by
        apply sum_le_sum
        intro j hj
        rw [abs_mul]
        refine (mul_le_mul (hτ j) (h1 j (mem_erase.mp hj).1) (abs_nonneg _) (by positivity [ha j])).trans_eq ?_
        ring
      _ = (∑ j ∈ I, a j)*(8*u*v) := (sum_mul _ _ _).symm
      _ ≤ 1*(8*u*v) := mul_le_mul_of_nonneg_right (by linarith only [hs, ha c]) (by positivity)
      _ = _ := one_mul _
  change |(∑ j ∈ I, a j*(1-G j))-1|≤_
  rw [hd]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul]
  nlinarith only [hτ c,mul_le_mul_of_nonneg_left (ham c) (mul_nonneg (by norm_num : (0:ℝ)≤2) hu),
    mul_le_mul hτc h0 (abs_nonneg _) (by positivity : 0≤2*u),hsum]

/-- La aproximación de inserción del menor tiene errores de masa de orden dos en cada
fila y columna conservadas. Se aplica al punto real en la clase estacionaria. -/
theorem margenes_menor_green {n : ℕ} (hn : 0<n) {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : p∈doublyStochastic ℝ (Fin n)) {C γ : ℝ} (hC : 0≤C) (hg : 0<γ)
    (hsize : 8*C≤n) (hm : ∀ i j, p i j≤C/n)
    (hgap : ∀ z, γ*(∑ i, z i^2) ≤ formaLineas (hessianoAjustado (p.map pesoTorre)) z)
    (e : Fin n × Fin n) :
    let B := (2*C^2+16*C*constanteGreen C γ)/(n:ℝ)^2
    (∀ i, i≠e.1 → |(∑ j ∈ univ.erase e.2, aproximacionMenorGreen p e i j)-1|≤B) ∧
      ∀ j, j≠e.2 → |(∑ i ∈ univ.erase e.1, aproximacionMenorGreen p e i j)-1|≤B := by
  let u := C/(n:ℝ)
  let v := constanteGreen C γ/(n:ℝ)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hu : 0≤u := div_nonneg hC hn0.le
  have hv : 0≤v := by dsimp [v,constanteGreen]; positivity
  have hs : u≤1/8 := (div_le_iff₀ hn0).mpr (by linarith)
  obtain ⟨hpos,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hp
  have hw := ward_margenes_green p (isUnit_iff_ne_zero.mpr (det_hessiano_pos_de_brecha _ hg hgap).ne') e
  have hge := green_torre_entrada hn hp hC hg hsize hm hgap
  have hE : 2*u^2+16*u*v = (2*C^2+16*C*constanteGreen C γ)/(n:ℝ)^2 := by dsimp [u,v]; ring
  dsimp only
  rw [← hE]
  constructor
  · intro i hi
    apply error_margen_green (fun j => p i j) (fun j => pesoTorre (p i j)) (fun j => greenCasillas p (i,j) e) e.2
      hu hv hs (hpos i) (hm i) (fun j => diferencia_peso_insercion (hpos i j) (hm i j) hs) (hr i) (by simpa [hi] using hw.1 i)
    · simpa [coincidencias,hi] using green_casillas_coincidencias hge (i,e.2) e
    · intro j hj
      exact green_casillas_disjuntas hge (i,j) e hi hj
  · intro j hj
    apply error_margen_green (fun i => p i j) (fun i => pesoTorre (p i j)) (fun i => greenCasillas p (i,j) e) e.1
      hu hv hs (fun i => hpos i j) (fun i => hm i j) (fun i => diferencia_peso_insercion (hpos i j) (hm i j) hs) (hc j)
      (by simpa [hj] using hw.2 j)
    · simpa [coincidencias,hj] using green_casillas_coincidencias hge (e.1,j) e
    · intro i hi
      exact green_casillas_disjuntas hge (i,j) e hi hj

end Erdos725.Articulo1
