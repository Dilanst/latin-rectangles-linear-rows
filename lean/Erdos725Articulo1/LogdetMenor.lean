import Erdos725Articulo1.LogdetInterpolado
import Erdos725Articulo1.EstabilidadMenor

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo1

private noncomputable def indicesRetenidos {k K : ℕ} (f : Fin k ↪ Fin K) : Matrix (Fin K) (Fin k) ℝ :=
  Matrix.of fun i j => if i=f j then 1 else 0

private theorem ortogonal_indices {k K : ℕ} (f : Fin k ↪ Fin K) :
    (indicesRetenidos f)ᵀ*indicesRetenidos f=1 := by
  ext i j
  simp [Matrix.mul_apply,indicesRetenidos,one_apply,f.injective.eq_iff,eq_comm]

private theorem norma_indices {k K : ℕ} (hk : 0<k) (f : Fin k ↪ Fin K) : ‖indicesRetenidos f‖=1 := by
  haveI : NeZero k := ⟨hk.ne'⟩
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self (indicesRetenidos f)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,ortogonal_indices,norm_one] at hh
  nlinarith [norm_nonneg (indicesRetenidos f)]

private noncomputable def extenderIndices {k K : ℕ} (f g : Fin k ↪ Fin K) (b : Matrix (Fin k) (Fin k) ℝ) :=
  indicesRetenidos f*b*(indicesRetenidos g)ᵀ

private theorem entrada_extendida {k K : ℕ} (f g : Fin k ↪ Fin K) (b : Matrix (Fin k) (Fin k) ℝ)
    (i j : Fin k) : extenderIndices f g b (f i) (g j)=b i j := by
  simp [extenderIndices,Matrix.mul_apply,indicesRetenidos,ite_mul,mul_ite,f.injective.eq_iff,g.injective.eq_iff]

private theorem norma_extendida {k K : ℕ} (hk : 0<k) (f g : Fin k ↪ Fin K) (b : Matrix (Fin k) (Fin k) ℝ) :
    ‖extenderIndices f g b‖≤‖b‖ := by
  have ht : ‖(indicesRetenidos g)ᵀ‖=‖indicesRetenidos g‖ := by simpa using Matrix.l2_opNorm_conjTranspose (indicesRetenidos g)
  calc
    _ ≤ ‖indicesRetenidos f*b‖ * ‖(indicesRetenidos g)ᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖indicesRetenidos f‖ * ‖b‖)*‖(indicesRetenidos g)ᵀ‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = _ := by rw [ht,norma_indices hk f,norma_indices hk g,one_mul,mul_one]

private theorem cota_extendida {k K : ℕ} (f g : Fin k ↪ Fin K) (b : Matrix (Fin k) (Fin k) ℝ)
    {a : ℝ} (ha : 0≤a) (hb : ∀ i j, |b i j|≤a) (u v : Fin K) : |extenderIndices f g b u v|≤a := by
  by_cases hu : ∃ i, f i=u
  · obtain ⟨i,rfl⟩ := hu
    by_cases hv : ∃ j, g j=v
    · obtain ⟨j,rfl⟩ := hv
      rw [entrada_extendida]; exact hb i j
    · push_neg at hv
      simpa [extenderIndices,Matrix.mul_apply,indicesRetenidos,Ne.symm (hv _)] using ha
  · push_neg at hu
    simpa [extenderIndices,Matrix.mul_apply,indicesRetenidos,Ne.symm (hu _)] using ha

private theorem det_gram_extendido {k K : ℕ} (f g : Fin k ↪ Fin K) (b : Matrix (Fin k) (Fin k) ℝ) :
    let c := extenderIndices f g b
    (1-cᵀ*c).det=(1-bᵀ*b).det := by
  let F := indicesRetenidos f
  let G := indicesRetenidos g
  have he : (extenderIndices f g b)ᵀ*extenderIndices f g b=G*(bᵀ*b)*Gᵀ := by
    simp only [extenderIndices,transpose_mul,transpose_transpose,Matrix.mul_assoc]
    change G*(bᵀ*(Fᵀ*(F*(b*Gᵀ))))=G*(bᵀ*(b*Gᵀ))
    rw [← Matrix.mul_assoc Fᵀ F,show Fᵀ*F=1 from ortogonal_indices f,Matrix.one_mul]
  dsimp only
  rw [he,Matrix.det_one_sub_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,show Gᵀ*G=1 from ortogonal_indices g,one_mul]

private theorem det_simetrico_gram {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) :
    (1+(Matrix.fromBlocks 0 b bᵀ 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).det =
    (1-bᵀ*b).det := by
  rw [← Matrix.fromBlocks_one,Matrix.fromBlocks_add]; simp [Matrix.det_one_sub_mul_comm b bᵀ]

private theorem entrada_centrada_clase {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M : ℝ} (hM : 1≤M) (hu : ∀ i j, D i j≤M/n) (i j : Fin n) :
    |(D-U n) i j|≤M/n := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  change |D i j-1/(n:ℝ)|≤M/n
  exact abs_le.mpr ⟨by linarith [div_le_div_of_nonneg_right hM hn0.le,nonneg_of_mem_doublyStochastic hD (i:=i) (j:=j)],
    by linarith [hu i j,one_div_pos.mpr hn0]⟩

/-- Comparación directa de los determinantes estáticos de un menor y su matriz de partida,
por la fórmula diferencial de Jacobi. -/
theorem logdet_menor {k K r : ℕ} (hk : 0<k) (hK : K=k+r) (hr : r≤k)
    {D : Matrix (Fin K) (Fin K) ℝ} {Q : Matrix (Fin k) (Fin k) ℝ} (f g : Fin k ↪ Fin K)
    {M γ A : ℝ} (hM : 1≤M) (hγ : 0<γ) (hA : 0≤A)
    (hD : D ∈ doublyStochastic ℝ (Fin K)) (hQ : Q ∈ doublyStochastic ℝ (Fin k))
    (hu : ∀ i j, D i j≤M/K) (hv : ∀ i j, Q i j≤2*M/k)
    (hgap : ‖D-U K‖≤1-γ) (hgap' : ‖Q-U k‖≤1-γ/2)
    (he : ∀ i j, |(Q-U k) i j-(D-U K) (f i) (g j)|≤A/(K:ℝ)^2) :
    let b := D-U K
    let c := Q-U k
    |Real.log (1-cᵀ*c).det-Real.log (1-bᵀ*b).det| ≤
      ((2*A+32*r*M)*(1+16*M/γ))/(K:ℝ) := by
  let b := D-U K
  let c := Q-U k
  let Z := extenderIndices f g c
  let S := (univ.map (f.sumMap g))ᶜ
  let a := 4*M/(K:ℝ)
  let B₀ := (Matrix.fromBlocks 0 b bᵀ 0 : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ)
  let C₀ := (Matrix.fromBlocks 0 Z Zᵀ 0 : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ)
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hKr : 0<K := by omega
  haveI : NeZero K := ⟨hKr.ne'⟩
  have hKR : 0<(K:ℝ) := by exact_mod_cast hKr
  have h2 : (K:ℝ)≤2*k := by exact_mod_cast (show K≤2*k by omega)
  have hM0 := zero_le_one.trans hM
  have ha : 0≤a := by dsimp [a]; positivity
  have hsym (t : Matrix (Fin K) (Fin K) ℝ) :
      (Matrix.fromBlocks 0 t tᵀ 0 : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℝ)ᵀ=Matrix.fromBlocks 0 t tᵀ 0 := by
    ext i j; cases i <;> cases j <;> rfl
  have htop : M/K≤a := by dsimp [a]; gcongr; linarith
  have htop' : 2*M/k≤a := (div_le_div_iff₀ hkR hKR).mpr (by nlinarith [mul_le_mul_of_nonneg_left h2 hM0])
  have hBig (i j : Fin K ⊕ Fin K) : |B₀ i j|≤a := by
    cases i <;> cases j <;> first | exact (entrada_centrada_clase hKr hD hM hu _ _).trans htop | simpa [B₀] using ha
  have hZ (i j : Fin K) : |Z i j|≤a :=
    cota_extendida f g c ha (fun u v => (entrada_centrada_clase hk hQ (by linarith : 1≤2*M) hv u v).trans htop') _ _
  have hSmall (i j : Fin K ⊕ Fin K) : |C₀ i j|≤a := by
    cases i <;> cases j <;> first | exact hZ _ _ | simpa [C₀] using ha
  have hnear (i : Fin K ⊕ Fin K) (hi : i ∉ S) (j : Fin K ⊕ Fin K) (hj : j ∉ S) :
      |C₀ i j-B₀ i j|≤A/(K:ℝ)^2 := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp (notMem_compl.mp hi)
    obtain ⟨j,_,rfl⟩ := mem_map.mp (notMem_compl.mp hj)
    cases i <;> cases j <;> first
      | simpa [C₀,B₀,Z,entrada_extendida,c,b] using he _ _
      | simpa [C₀,B₀] using div_nonneg hA (sq_nonneg (K:ℝ))
  have hcard : S.card=2*r := by simp [S,card_compl,hK]; omega
  have hh := logdet_por_lineas B₀ C₀ S (hsym _) (hsym _) (by linarith : 0<γ/2) ha
    (div_nonneg hA (sq_nonneg _)) ((norma_bloque_simetrico b).trans (hgap.trans (by linarith)))
    ((norma_bloque_simetrico Z).trans ((norma_extendida hk f g c).trans hgap')) hBig hSmall hnear
  change |Real.log (1-cᵀ*c).det-Real.log (1-bᵀ*b).det|≤_
  rw [← det_gram_extendido f g c,← det_simetrico_gram Z,← det_simetrico_gram b]
  apply hh.trans_eq
  rw [hcard,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  dsimp [a]
  field_simp
  ring

end Erdos725.Articulo1

