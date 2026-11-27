import Erdos725Articulo1.ModoSchurTorre

open Finset Matrix
namespace Erdos725.Articulo1

/-- Peso perdido por cada línea retenida al eliminar la casilla (r,c). -/
noncomputable def pesoRetirado {n : ℕ} (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (r c : Fin (n+1)) :
    LineaT n → ℝ := Sum.elim (fun a => D (r.succAbove a) c) (fun b => D r (c.succAbove b))

theorem hessiano_retenido {n : ℕ} (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (r c : Fin (n+1)) :
    let i := indiceRetenido r c
    (operadorIncidencia D).submatrix i i=operadorIncidencia (D.submatrix r.succAbove c.succAbove)+
      diagonal (pesoRetirado D r c) := by
  let R := D.submatrix r.succAbove c.succAbove
  let i := indiceRetenido r c
  have hmass (a : LineaT n) : (∑ s, masaBloque D (i a) s)=
      (∑ s, masaBloque R a s)+pesoRetirado D r c a := by
    cases a with
    | inl a =>
      simpa [i,R,masaBloque,indiceRetenido,Fintype.sum_sum_type,pesoRetirado,add_comm] using
        Fin.sum_univ_succAbove (fun j => D (r.succAbove a) j) c
    | inr b =>
      simpa [i,R,masaBloque,indiceRetenido,Fintype.sum_sum_type,pesoRetirado,add_comm] using
        Fin.sum_univ_succAbove (fun j => D j (c.succAbove b)) r
  have hbij : Function.Injective i := by
    rintro (a|a) (b|b) <;> simp [i,indiceRetenido]
  have hb (a b : LineaT n) : masaBloque D (i a) (i b)=masaBloque R a b := by cases a <;> cases b <;> rfl
  dsimp only
  ext a b
  change diagonal (fun u => ∑ s, masaBloque D u s) (i a) (i b)+masaBloque D (i a) (i b)=
    diagonal (fun u => ∑ s, masaBloque R u s) a b+masaBloque R a b+diagonal (pesoRetirado D r c) a b
  rw [hb]
  by_cases ha : a=b
  · subst b; simp only [diagonal_apply_eq,hmass]; ring
  · simp [ha,hbij.eq_iff]

/-- El complemento físico P se calcula con el hessiano del peso restringido, el término
diagonal de pérdida y la corrección de Schur [parte_03.tex:61–65]. -/
theorem formula_complemento_schur {n : ℕ} (D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (r c : Fin (n+1)) :
    complementoSchur D r c=operadorIncidencia (D.submatrix r.succAbove c.succAbove)+
      diagonal (pesoRetirado D r c)-correccionSchur D r c := by
  rw [complementoSchur,hessiano_retenido]

end Erdos725.Articulo1

