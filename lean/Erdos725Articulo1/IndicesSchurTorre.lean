import Erdos725Articulo1.GreenInsercion
import Erdos725Articulo1.ProyeccionTorre

open Finset Matrix
namespace Erdos725.Articulo1

def indiceMarcado {n : ℕ} (r c : Fin (n+1)) : Bool → LineaT (n+1)
  | false => .inl r
  | true => .inr c

def indiceRetenido {n : ℕ} (r c : Fin (n+1)) : LineaT n → LineaT (n+1) :=
  Sum.map r.succAbove c.succAbove

/-- Reordenación de las líneas en las dos eliminadas por una casilla y las retenidas. -/
noncomputable def indicesSchur {n : ℕ} (r c : Fin (n+1)) : Bool ⊕ LineaT n ≃ LineaT (n+1) :=
  Equiv.ofBijective (Sum.elim (indiceMarcado r c) (indiceRetenido r c)) (by
    constructor
    · intro a b
      rcases a with (a|a) | (a|a) <;> rcases b with (b|b) | (b|b) <;>
        simp [indiceMarcado,indiceRetenido,Fin.succAbove_ne,Fin.ne_succAbove]
    · rintro (i|j)
      · rcases r.eq_self_or_eq_succAbove i with hi | ⟨a,ha⟩
        · exact ⟨.inl false,by rw [hi]; rfl⟩
        · exact ⟨.inr (.inl a),by rw [ha]; rfl⟩
      · rcases c.eq_self_or_eq_succAbove j with hj | ⟨a,ha⟩
        · exact ⟨.inl true,by rw [hj]; rfl⟩
        · exact ⟨.inr (.inr a),by rw [ha]; rfl⟩)

theorem bloque_del_producto {n : ℕ} {ι κ : Type*} (r c : Fin (n+1))
    (M N : Matrix (LineaT (n+1)) (LineaT (n+1)) ℝ) (a : ι → LineaT (n+1)) (b : κ → LineaT (n+1)) :
    (M*N).submatrix a b=M.submatrix a (indiceMarcado r c)*N.submatrix (indiceMarcado r c) b+
      M.submatrix a (indiceRetenido r c)*N.submatrix (indiceRetenido r c) b := by
  ext i j
  have he := (indicesSchur r c).sum_comp (fun t => M (a i) t*N t (b j))
  rw [Fintype.sum_sum_type] at he
  exact he.symm

theorem modo_nulo_incidencia {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    operadorIncidencia D *ᵥ signoLinea=0 ∧ signoLinea ᵥ* operadorIncidencia D=0 := by
  have he : operadorIncidencia D *ᵥ signoLinea=0 := by
    ext i
    cases i <;> simp [operadorIncidencia,mulVec,dotProduct,Fintype.sum_sum_type,signoLinea,masaBloque,
      diagonal_apply,ite_mul,add_mul,sum_add_distrib]
  refine ⟨he,?_⟩
  have ht : (operadorIncidencia D)ᵀ=operadorIncidencia D := by
    have hb : (masaBloque D)ᵀ=masaBloque D := by ext i j; cases i <;> cases j <;> rfl
    simp [operadorIncidencia,hb]
  rw [← ht,vecMul_transpose,he]

theorem producto_green_sin_modo {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hu : IsUnit (hessianoAjustado D).det) :
    let T := operadorIncidencia D
    let P := mediaSignada n
    let G := (hessianoAjustado D)⁻¹
    T*G=1-P ∧ G*T=1-P ∧ P*T=0 := by
  let T := operadorIncidencia D
  let P := mediaSignada n
  let G := (hessianoAjustado D)⁻¹
  let v : LineaT n → ℝ := signoLinea
  let w : LineaT n → ℝ := (1/(2*(n:ℝ))) • v
  have heP : P=vecMulVec v w := by ext i j; simp [P,v,w,mediaSignada,vecMulVec_apply]; ring
  have hv := modo_nulo_incidencia D
  have hPT : P*T=0 := by
    rw [heP,vecMulVec_mul]
    simp only [w,smul_vecMul,show v ᵥ* T=0 from hv.2,smul_zero,vecMulVec_zero]
  have hTP : T*P=0 := by rw [heP,mul_vecMulVec,show T *ᵥ v=0 from hv.1,zero_vecMulVec]
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hdot : w ⬝ᵥ v=1 := by
    simp [w,v,dotProduct,signoLinea,Fintype.sum_sum_type]
    field_simp; ring
  have hPP : P*P=P := by rw [heP,vecMulVec_mul_vecMulVec,hdot,one_smul]
  have he : hessianoAjustado D=T+P := rfl
  have h1 : (T+P)*G=1 := he ▸ mul_nonsing_inv _ hu
  have h2 : G*(T+P)=1 := he ▸ nonsing_inv_mul _ hu
  have hPG : P*G=P := calc
    _ = (P*(T+P))*G := by rw [mul_add,hPT,hPP,zero_add]
    _ = P := by rw [Matrix.mul_assoc,h1,mul_one]
  have hGP : G*P=P := calc
    _ = G*((T+P)*P) := by rw [add_mul,hTP,hPP,zero_add]
    _ = P := by rw [← Matrix.mul_assoc,h2,one_mul]
  rw [add_mul,hPG] at h1
  rw [mul_add,hGP] at h2
  exact ⟨eq_sub_of_add_eq h1,eq_sub_of_add_eq h2,hPT⟩

end Erdos725.Articulo1

