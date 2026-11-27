import Erdos725Articulo1.EscalaMenor

open Finset Matrix

namespace Erdos725.Articulo1

/-- Factor exacto del permanente al escalar el menor real. -/
theorem permanente_escala_menor {k K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ)
    (f g : Fin k ↪ Fin K) (z y : Fin k → ℝ) :
    (escalarMenor D f g z y).permanent =
      Real.exp ((∑ i, z i)+(∑ j, y j))*(D.submatrix f g).permanent := by
  simp only [Matrix.permanent,escalarMenor,Matrix.of_apply,submatrix_apply,prod_mul_distrib,Real.exp_add,
    ← Real.exp_sum,mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [Equiv.sum_comp σ z]
  ring

private theorem masa_omitida {k K r : ℕ} (hK : K=k+r) {D : Matrix (Fin K) (Fin K) ℝ}
    (f g : Fin k ↪ Fin K) (hD : D ∈ doublyStochastic ℝ (Fin K)) {M : ℝ}
    (hu : ∀ i j, D i j≤M/K) :
    |(k:ℝ)-(∑ i, ∑ j, D (f i) (g j))-r|≤r^2*M/K := by
  let R := univ.map f
  let C := univ.map g
  let x := ∑ i ∈ R, ∑ j ∈ C, D i j
  let y := ∑ i ∈ R, ∑ j ∈ Cᶜ, D i j
  let w := ∑ i ∈ Rᶜ, ∑ j ∈ Cᶜ, D i j
  have hR : R.card=k := by simp [R]
  have hRc : Rᶜ.card=r := by simp [R,card_compl,hK]
  have hCc : Cᶜ.card=r := by simp [C,card_compl,hK]
  obtain ⟨hp,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp hD
  have hxy : x+y=(k:ℝ) := by
    dsimp only [x,y]; rw [← sum_add_distrib]; simp [sum_add_sum_compl,hr,hR]
  have hyw : y+w=(r:ℝ) := by
    dsimp only [y,w]
    rw [sum_comm (s:=R),sum_comm (s:=Rᶜ),← sum_add_distrib]
    simp [sum_add_sum_compl,hc,hCc]
  have hge : 0≤w := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hp _ _
  have hle : w≤r^2*M/K := calc
    _ ≤ ∑ _i ∈ Rᶜ, ∑ _j ∈ Cᶜ, M/K := sum_le_sum fun i _ => sum_le_sum fun j _ => hu i j
    _ = _ := by simp [hRc,hCc]; ring
  have hx : (∑ i, ∑ j, D (f i) (g j))=x := by simp [x,R,C]
  rw [hx,show (k:ℝ)-x-r= -w by linarith,abs_neg,abs_of_nonneg hge]
  exact hle

/-- La suma de los potenciales cancela el término principal de la normalización factorial.
El error procede del bloque suprimido, de los márgenes iniciales y del resto exponencial. -/
theorem suma_potenciales_menor {k K r : ℕ} (hk : 0<k) (hK : K=k+r) {D : Matrix (Fin K) (Fin K) ℝ}
    (f g : Fin k ↪ Fin K) (z y : Fin k → ℝ) (hD : D ∈ doublyStochastic ℝ (Fin K)) {M H : ℝ}
    (hM : 0≤M) (hH : 0≤H) (hsize : 2*H≤K) (hu : ∀ i j, D i j≤M/K)
    (hz : ∀ i, |z i|≤H/K) (hy : ∀ j, |y j|≤H/K)
    (hQ : escalarMenor D f g z y ∈ doublyStochastic ℝ (Fin k)) :
    |(∑ i, z i)+(∑ j, y j)-r|≤(8*H^2+2*r*M*H+r^2*M)/K := by
  let P := D.submatrix f g
  let Q := escalarMenor D f g z y
  let X := ∑ i, ∑ j, P i j
  let S := ∑ i, ∑ j, P i j*(z i+y j)
  let L := (∑ i, z i)+(∑ j, y j)
  let a := H/(K:ℝ)
  let d := (r:ℝ)*M/K
  have hKR : 0<(K:ℝ) := by exact_mod_cast (show 0<K by omega)
  have hkK : (k:ℝ)≤K := by exact_mod_cast (show k≤K by omega)
  have ha : 0≤a := by dsimp [a]; positivity
  have hpos (i j : Fin k) : 0≤P i j := nonneg_of_mem_doublyStochastic hD
  have htrue := margenes_iniciales hK f g hD hu
  have hrow (i : Fin k) : |(∑ j, P i j)-1|≤d := by
    simpa [defectoLinea,masaBloque,Fintype.sum_sum_type,P,d] using htrue.2.2 (.inl i)
  have hcol (j : Fin k) : |(∑ i, P i j)-1|≤d := by
    simpa [defectoLinea,masaBloque,Fintype.sum_sum_type,P,d] using htrue.2.2 (.inr j)
  have hX : X≤(k:ℝ) := calc
    _ ≤ ∑ _i : Fin k, (1:ℝ) := sum_le_sum fun i _ => by
      simpa [masaBloque,Fintype.sum_sum_type,P] using htrue.2.1 (.inl i)
    _ = _ := by simp
  have coord (v s : Fin k → ℝ) (hv : ∀ i, |v i|≤a) (hs : ∀ i, |s i-1|≤d) :
      |∑ i, v i*(s i-1)|≤k*(a*d) := calc
    _ ≤ ∑ i, |v i*(s i-1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, a*d := sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul (hv i) (hs i) (abs_nonneg _) ha
    _ = _ := by simp
  have hSL : |S-L|≤2*k*(a*d) := by
    have he : S-L=(∑ i, z i*((∑ j, P i j)-1))+(∑ j, y j*((∑ i, P i j)-1)) := by
      simp only [S,L,mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,← sum_mul]
      rw [sum_comm (f:=fun i j => P i j*y j)]
      simp_rw [← sum_mul,mul_comm (z _) _,mul_comm (y _) _]
      ring
    rw [he]; apply (abs_add_le _ _).trans
    linarith [coord z _ hz hrow,coord y _ hy hcol]
  have hr (i j : Fin k) : |restoEscala (z i+y j)|≤8*a^2 := by
    have hs : |z i+y j|≤2*a := (abs_add_le _ _).trans (by linarith [show |z i|≤a from hz i,show |y j|≤a from hy j])
    have h1 : 2*a≤1 := by dsimp [a]; rw [← mul_div_assoc]; exact (div_le_one hKR).mpr hsize
    have hh := resto_escala_lipschitz (a:=z i+y j) (b:=0) hs (by simpa using mul_nonneg (by norm_num : 0≤(2:ℝ)) ha) h1
    simp only [restoEscala,Real.exp_zero,sub_self,sub_zero] at hh
    change |Real.exp (z i+y j)-1-(z i+y j)|≤_
    nlinarith [mul_le_mul_of_nonneg_left hs ha]
  have hsQR (i j : Fin k) : Q i j=P i j+P i j*(z i+y j)+P i j*restoEscala (z i+y j) := by
    dsimp [P,Q,escalarMenor,restoEscala]; rw [Real.exp_add]; ring
  have hsumQ : (∑ i, ∑ j, Q i j)=(k:ℝ) := by
    simp only [show ∀ i, ∑ j, Q i j=1 from (mem_doublyStochastic_iff_sum.mp hQ).2.1,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hsave : (k:ℝ)-X-S=∑ i, ∑ j, P i j*restoEscala (z i+y j) := by
    simp only [hsQR,sum_add_distrib] at hsumQ
    dsimp only [X,S]; linarith
  have hXS : |(k:ℝ)-X-S|≤K*(8*a^2) := by
    rw [hsave]
    apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)).trans
    calc
      _ ≤ ∑ i, ∑ j, P i j*(8*a^2) := sum_le_sum fun i _ => sum_le_sum fun j _ => by
        rw [abs_mul,abs_of_nonneg (hpos i j)]; exact mul_le_mul_of_nonneg_left (hr i j) (hpos i j)
      _ ≤ _ := by simp_rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hX.trans hkK) (by positivity)
  have hmass : |(k:ℝ)-X-r|≤r^2*M/K := masa_omitida hK f g hD hu
  have hsum : |L-r| ≤ 2*k*(a*d)+K*(8*a^2)+r^2*M/K := by
    have he : L-r = (L-S)-((k:ℝ)-X-S)+((k:ℝ)-X-r) := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    apply add_le_add _ hmass
    apply (abs_sub _ _).trans
    rw [abs_sub_comm L S]
    exact add_le_add hSL hXS
  apply hsum.trans
  have had : 0≤a*d := by dsimp [a,d]; positivity
  calc
    _ ≤ 2*K*(a*d)+K*(8*a^2)+r^2*M/K := by nlinarith [mul_le_mul_of_nonneg_right hkK had]
    _ = _ := by dsimp [a,d]; field_simp; ring

end Erdos725.Articulo1

