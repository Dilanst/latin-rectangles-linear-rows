import Erdos725Articulo1.CotasNewton

open Matrix Finset

namespace Erdos725.Articulo1

theorem diferencia_final_newton {p s H ε : ℝ} (hp : 0≤p) (he : p≤ε) (he1 : ε≤1/119)
    (hH : 1≤H) (hs : |s|≤1/8) (hr : |s|≤(412/100)*H*ε) :
    |raizTorre (p*Real.exp s)-p|≤p*(7*H*ε) := by
  have hd := resto_diferencias_newton hp (he.trans he1) hs (s:=s) (t:=0) (by norm_num) (le_refl _)
  simp only [Real.exp_zero,mul_one,mul_zero,sub_zero] at hd
  obtain ⟨h0,ht0,ht1⟩ := pesos_centro_newton hp (he.trans he1)
  let t := pendienteNewton p 0
  have hsum : raizTorre (p*Real.exp s)-p =
      ((raizTorre (p*Real.exp s)-t*s)-raizTorre p) + (t*s+(raizTorre p-p)) := by ring
  rw [hsum]
  apply (abs_add_le ..).trans ((add_le_add hd (abs_add_le ..)).trans _)
  rw [abs_mul,abs_of_nonneg (show 0≤t from hp.trans ht0)]
  have hA := mul_le_mul_of_nonneg_right ht1 (abs_nonneg s)
  have hB := mul_le_mul_of_nonneg_left hr hp
  have hC := mul_le_mul_of_nonneg_left he hp
  have hD := mul_le_mul_of_nonneg_right hH (mul_nonneg hp (hp.trans he))
  dsimp only [t]
  nlinarith only [hA,hB,hC,hD,h0,mul_nonneg hp (hp.trans he)]

theorem pequeno_newton_final {p s : ℝ} (hp : 0≤p) (he : p≤1/119) (hs : |s|≤1/8) :
    p*Real.exp s≤1/16 := by
  have he' := Real.abs_exp_sub_one_le (hs.trans (by norm_num))
  have ht : Real.exp s≤2 := by linarith [(abs_le.mp he').2]
  nlinarith only [mul_le_mul_of_nonneg_left ht hp,he]

theorem peso_final_newton {p s : ℝ} (hp : 0≤p) (he : p≤1/119) (hs : |s|≤1/8) :
    (88/100)*p≤pesoTorre (raizTorre (p*Real.exp s)) := by
  have hd := raiz_torre_datos (mul_nonneg hp (Real.exp_pos s).le) (pequeno_newton_final hp he hs)
  have h : pesoTorre (raizTorre (p*Real.exp s))=pendienteNewton p s := by
    rw [pesoTorre,hd.2.2.1,pendienteNewton]
    congr 1
    unfold raizTorre
    ring
  rw [h]
  exact (cotas_newton_raiz hp he hs).2.2

end Erdos725.Articulo1
