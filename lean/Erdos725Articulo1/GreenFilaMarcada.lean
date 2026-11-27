import Erdos725Articulo1.IndicesSchurTorre
import Erdos725Articulo1.MasasDelta

open Matrix Finset

namespace Erdos725.Articulo1

variable {n : ℕ}

/-- Las entradas rr y cc de la ecuación T G = I − Π, con la casilla marcada
extraída de cada suma [parte_04.tex, paso 2]. -/
theorem green_fila_columna_marcadas (p : Matrix (Fin n) (Fin n) ℝ)
    (hdet : IsUnit (hessianoAjustado (p.map pesoTorre)).det) (r c : Fin n) :
    let w := p.map pesoTorre
    let G := greenTorre p
    (∑ j ∈ univ.erase c, w r j*G (.inr j) (.inl r)) =
      1-1/(2*n)-(∑ j,w r j)*G (.inl r) (.inl r)-w r c*G (.inr c) (.inl r) ∧
    (∑ i ∈ univ.erase r, w i c*G (.inl i) (.inr c)) =
      1-1/(2*n)-(∑ i,w i c)*G (.inr c) (.inr c)-w r c*G (.inl r) (.inr c) := by
  let w := p.map pesoTorre
  let G := greenTorre p
  have h := (producto_green_sin_modo (Fin.pos r) w hdet).1
  change operadorIncidencia w*G=1-mediaSignada n at h
  have he (a : LineaT n) : (∑ j,masaBloque w a j)*G a a+∑ j, masaBloque w a j*G j a=
      1-(signoLinea a)^2/(2*n) := by
    have hh := congrFun (congrFun h a) a
    rw [show operadorIncidencia w*G=diagonal (fun i => ∑j,masaBloque w i j)*G+masaBloque w*G by
      unfold operadorIncidencia; rw [add_mul],Matrix.add_apply,diagonal_mul] at hh
    simpa only [Matrix.mul_apply,Matrix.sub_apply,Matrix.one_apply_eq,mediaSignada,Matrix.of_apply,sq] using hh
  constructor
  · have hrow := he (.inl r)
    simp [Fintype.sum_sum_type,masaBloque,signoLinea] at hrow
    have her := sum_erase_add (univ : Finset (Fin n)) (fun j => w r j*G (.inr j) (.inl r)) (mem_univ c)
    change _=1-1/(2*(n:ℝ))-(∑ j,w r j)*G (.inl r) (.inl r)-w r c*G (.inr c) (.inl r)
    dsimp only [w,G] at hrow her ⊢
    simp only [one_div,_root_.mul_inv_rev] at *
    linarith only [hrow,her]
  · have hcol := he (.inr c)
    simp [Fintype.sum_sum_type,masaBloque,signoLinea] at hcol
    have her := sum_erase_add (univ : Finset (Fin n)) (fun i => w i c*G (.inl i) (.inr c)) (mem_univ r)
    change _=1-1/(2*(n:ℝ))-(∑ i,w i c)*G (.inr c) (.inr c)-w r c*G (.inl r) (.inr c)
    dsimp only [w,G] at hcol her ⊢
    simp only [one_div,_root_.mul_inv_rev] at *
    linarith only [hcol,her]

noncomputable def fronteraH7 (r c : Fin n) (f g : Fin n→ℝ) :=
  (∑ j ∈ univ.erase c,f j)+(∑ i ∈ univ.erase r,g i)

theorem contraccion_frontera_green (p : Matrix (Fin n) (Fin n) ℝ)
    (hdet : IsUnit (hessianoAjustado (p.map pesoTorre)).det) (r c : Fin n) :
    let w := p.map pesoTorre
    let G := greenTorre p
    let mr := ∑ j,w r j
    let mc := ∑ i,w i c
    let gr := G (.inl r) (.inl r)
    let gc := G (.inr c) (.inr c)
    let gx := G (.inl r) (.inr c)
    let ii := fronteraH7 r c (fun j => w r j*G (.inr j) (.inr j)) (fun i => w i c*G (.inl i) (.inl i))
    let S3 := fronteraH7 r c (fun j => w r j*(greenCasillas p (r,j) (r,j)-2))
      (fun i => w i c*(greenCasillas p (i,c) (i,c)-2))
    ii-S3=(2-gr)*(mr-w r c)+(2-gc)*(mc-w r c)-
      2*(1-1/(2*n)-mr*gr-w r c*gx)-2*(1-1/(2*n)-mc*gc-w r c*gx) := by
  let w := p.map pesoTorre
  let G := greenTorre p
  have hsym (x y) : G x y=G y x := congrFun (congrFun (simetria_inversa_hessiano w) y) x
  obtain ⟨hr,hc⟩ := green_fila_columna_marcadas p hdet r c
  have fit (T : Finset (Fin n)) (q a b : Fin n→ℝ) (g : ℝ) :
      (∑ i ∈ T,q i*a i)-(∑ i ∈ T,q i*(a i+g+2*b i-2)) =
        (2-g)*(∑ i ∈ T,q i)-2*(∑ i ∈ T,q i*b i) := by
    simp only [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hdiag (i j : Fin n) : greenCasillas p (i,j) (i,j)=G (.inl i) (.inl i)+G (.inr j) (.inr j)+2*G (.inl i) (.inr j) := by
    change _+_+G (.inr j) (.inl i)+_=_
    rw [hsym (.inr j) (.inl i)]
    ring
  have hrow (j) : greenCasillas p (r,j) (r,j)=G (.inr j) (.inr j)+G (.inl r) (.inl r)+2*G (.inr j) (.inl r) := by
    rw [hdiag,hsym (.inl r) (.inr j)]
    ring
  have h1 := fit (univ.erase c) (w r) (fun j => G (.inr j) (.inr j)) (fun j => G (.inr j) (.inl r)) (G (.inl r) (.inl r))
  have h2 := fit (univ.erase r) (fun i => w i c) (fun i => G (.inl i) (.inl i)) (fun i => G (.inl i) (.inr c)) (G (.inr c) (.inr c))
  dsimp only at h1 h2 ⊢
  dsimp only [fronteraH7]
  simp only [hrow,hdiag]
  change (∑ j ∈ univ.erase c, w r j*G (.inr j) (.inl r)) = _ at hr
  change (∑ i ∈ univ.erase r, w i c*G (.inl i) (.inr c)) = _ at hc
  rw [hr] at h1
  rw [hc] at h2
  have hm1 := sum_erase_add (univ : Finset (Fin n)) (w r) (mem_univ c)
  have hm2 := sum_erase_add (univ : Finset (Fin n)) (fun i => w i c) (mem_univ r)
  rw [show (∑ j ∈ univ.erase c,w r j)=(∑ j,w r j)-w r c by linarith only [hm1]] at h1
  rw [show (∑ i ∈ univ.erase r,w i c)=(∑ i,w i c)-w r c by linarith only [hm2]] at h2
  change _=1-1/(2*(n:ℝ))-(∑ j,w r j)*G (.inl r) (.inl r)-w r c*G (.inr c) (.inl r) at hr
  dsimp only [G,w] at h1 h2 hsym ⊢
  rw [← hsym (.inl r) (.inr c)] at h1
  linear_combination h1+h2

end Erdos725.Articulo1
