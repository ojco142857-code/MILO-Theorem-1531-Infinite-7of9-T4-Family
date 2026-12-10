import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Teorema #1531 del Índice Maestro de MILO — Extracto puro (infinitud_familia_7de9_T4_primitiva_8_150)

Fuente exacta en el proyecto MILO:
FORMAL_N3/FamiliaInfinita7de9_ConSigno_y_K3_8_150.lean, líneas 21-825 (Sección 8.150).

Certifica incondicionalmente que, para todo umbral N : ℕ, existe una tupla coprima
de enteros positivos (a, b, c, d) con a > N, a ≠ b, 2a² - b² = c², a² + 8b² = d²
tal que matrizT4 a b es un cuadrado mágico 3×3 primitivo (gcd = 1), con las 8 sumas
iguales, 9 entradas no nulas y distintas, centro cuadrado E = 4a²b² > 4N² y 7 cuadrados
con signo (+5 / -2) en geometría T4 (estrictamente distinta de AB1).
-/

namespace MILO_Seccion_8_150

private lemma coprime_of_bezout {a b : ℕ} (u v : ℤ) (h : u * (a : ℤ) + v * (b : ℤ) = 1) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd a b
  have hga : (g : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)
  have hgb : (g : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)
  have hg1 : (g : ℤ) ∣ 1 := by
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_right hga u) (dvd_mul_of_dvd_right hgb v)
  have hg1_nat : g ∣ 1 := by exact_mod_cast hg1
  exact Nat.dvd_one.mp hg1_nat

/-- Matriz 3×3 de enteros. -/
structure Matriz3x3 where
  c00 : ℤ
  c01 : ℤ
  c02 : ℤ
  c10 : ℤ
  c11 : ℤ
  c12 : ℤ
  c20 : ℤ
  c21 : ℤ
  c22 : ℤ

/-- Las ocho sumas (3 filas, 3 columnas y 2 diagonales) coinciden con `3 * c11`. -/
def EsMagica (M : Matriz3x3) : Prop :=
  M.c00 + M.c01 + M.c02 = 3 * M.c11 ∧
  M.c10 + M.c11 + M.c12 = 3 * M.c11 ∧
  M.c20 + M.c21 + M.c22 = 3 * M.c11 ∧
  M.c00 + M.c10 + M.c20 = 3 * M.c11 ∧
  M.c01 + M.c11 + M.c21 = 3 * M.c11 ∧
  M.c02 + M.c12 + M.c22 = 3 * M.c11 ∧
  M.c00 + M.c11 + M.c22 = 3 * M.c11 ∧
  M.c02 + M.c11 + M.c20 = 3 * M.c11

/-- Las nueve entradas son estrictamente no nulas. -/
def NueveNoNulas (M : Matriz3x3) : Prop :=
  M.c00 ≠ 0 ∧ M.c01 ≠ 0 ∧ M.c02 ≠ 0 ∧
  M.c10 ≠ 0 ∧ M.c11 ≠ 0 ∧ M.c12 ≠ 0 ∧
  M.c20 ≠ 0 ∧ M.c21 ≠ 0 ∧ M.c22 ≠ 0

/-- Las nueve entradas son distintas dos a dos (los 36 pares). -/
def NueveDistintas (M : Matriz3x3) : Prop :=
  M.c00 ≠ M.c01 ∧ M.c00 ≠ M.c02 ∧ M.c00 ≠ M.c10 ∧ M.c00 ≠ M.c11 ∧
  M.c00 ≠ M.c12 ∧ M.c00 ≠ M.c20 ∧ M.c00 ≠ M.c21 ∧ M.c00 ≠ M.c22 ∧
  M.c01 ≠ M.c02 ∧ M.c01 ≠ M.c10 ∧ M.c01 ≠ M.c11 ∧ M.c01 ≠ M.c12 ∧
  M.c01 ≠ M.c20 ∧ M.c01 ≠ M.c21 ∧ M.c01 ≠ M.c22 ∧
  M.c02 ≠ M.c10 ∧ M.c02 ≠ M.c11 ∧ M.c02 ≠ M.c12 ∧ M.c02 ≠ M.c20 ∧
  M.c02 ≠ M.c21 ∧ M.c02 ≠ M.c22 ∧
  M.c10 ≠ M.c11 ∧ M.c10 ≠ M.c12 ∧ M.c10 ≠ M.c20 ∧ M.c10 ≠ M.c21 ∧ M.c10 ≠ M.c22 ∧
  M.c11 ≠ M.c12 ∧ M.c11 ≠ M.c20 ∧ M.c11 ≠ M.c21 ∧ M.c11 ≠ M.c22 ∧
  M.c12 ≠ M.c20 ∧ M.c12 ≠ M.c21 ∧ M.c12 ≠ M.c22 ∧
  M.c20 ≠ M.c21 ∧ M.c20 ≠ M.c22 ∧
  M.c21 ≠ M.c22

/-- Primitividad global: todo divisor natural común de las 9 entradas es 1. -/
def EsPrimitiva (M : Matriz3x3) : Prop :=
  ∀ d : ℕ,
    d ∣ M.c00.natAbs → d ∣ M.c01.natAbs → d ∣ M.c02.natAbs →
    d ∣ M.c10.natAbs → d ∣ M.c11.natAbs → d ∣ M.c12.natAbs →
    d ∣ M.c20.natAbs → d ∣ M.c21.natAbs → d ∣ M.c22.natAbs →
    d = 1

/-- Cuadrado positivo no nulo `+r²`. -/
def EsCuadradoPos (x : ℤ) : Prop := ∃ r : ℤ, r ≠ 0 ∧ x = r ^ 2

/-- Cuadrado negativo no nulo `-r²`. -/
def EsCuadradoNeg (x : ℤ) : Prop := ∃ r : ℤ, r ≠ 0 ∧ x = -(r ^ 2)

/-- Cuadrado con signo `±r²`. -/
def EsCuadradoConSigno (x : ℤ) : Prop := ∃ r : ℤ, x = r ^ 2 ∨ x = -(r ^ 2)

/-- Matriz paramétrica de la familia elíptica `F_{MILO-7/9}` en geometría `T4` (`3 T2 + 1 T0`). -/
def matrizT4 (a b : ℤ) : Matriz3x3 where
  c00 := 4 * b ^ 2 * (2 * a ^ 2 - b ^ 2)
  c01 := (a ^ 2 + 2 * b ^ 2) ^ 2
  c02 := -(a ^ 4)
  c10 := -(a ^ 4 + 4 * a ^ 2 * b ^ 2 - 4 * b ^ 4)
  c11 := 4 * a ^ 2 * b ^ 2
  c12 := a ^ 4 + 12 * a ^ 2 * b ^ 2 - 4 * b ^ 4
  c20 := a ^ 2 * (a ^ 2 + 8 * b ^ 2)
  c21 := -((a ^ 2 - 2 * b ^ 2) ^ 2)
  c22 := 4 * b ^ 4

/-- Certificación de los 7 cuadrados con signo (`+5 / -2`) en geometría `T4` (lados opuestos `c10, c12` libres). -/
def TieneSieteCuadradosT4 (M : Matriz3x3) : Prop :=
  EsCuadradoPos M.c00 ∧ EsCuadradoPos M.c01 ∧ EsCuadradoNeg M.c02 ∧
  EsCuadradoPos M.c11 ∧
  EsCuadradoPos M.c20 ∧ EsCuadradoNeg M.c21 ∧ EsCuadradoPos M.c22

private lemma paridad_ab_de_2a2_sub_b2_eq_c2 {a b c : ℤ}
    (hcop : Nat.Coprime a.natAbs b.natAbs) (hc : 2 * a ^ 2 - b ^ 2 = c ^ 2) :
    a % 2 = 1 ∧ b % 2 = 1 := by
  have hb_odd : b % 2 = 1 := by
    by_contra hbe
    have hb0 : b % 2 = 0 := by omega
    have h2b : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero hb0
    rcases h2b with ⟨b', rfl⟩
    have hc2_even : c ^ 2 % 2 = 0 := by
      have : c ^ 2 = 2 * (a ^ 2 - 2 * b' ^ 2) := by linarith
      omega
    have hc0 : c % 2 = 0 := by
      have hmod : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases hmod with h | h
      · exact h
      · have : c ^ 2 % 2 = 1 := by
          have : c = 2 * (c / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        omega
    rcases Int.dvd_of_emod_eq_zero hc0 with ⟨c', rfl⟩
    have ha2_even : a ^ 2 % 2 = 0 := by
      have : 2 * a ^ 2 = 4 * (b' ^ 2 + c' ^ 2) := by linarith
      omega
    have ha0 : a % 2 = 0 := by
      have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hmod with h | h
      · exact h
      · have : a ^ 2 % 2 = 1 := by
          have : a = 2 * (a / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        omega
    have h2a_nat : 2 ∣ a.natAbs := by omega
    have h2b_nat : 2 ∣ (2 * b').natAbs := by omega
    have h2dvd1 : 2 ∣ Nat.gcd a.natAbs (2 * b').natAbs := Nat.dvd_gcd h2a_nat h2b_nat
    rw [hcop.gcd_eq_one] at h2dvd1
    omega
  have ha_odd : a % 2 = 1 := by
    have hb_sq_mod8 : b ^ 2 % 8 = 1 := by
      have : b = 2 * (b / 2) + 1 := by omega
      have hk : (b / 2) % 2 = 0 ∨ (b / 2) % 2 = 1 := by omega
      rcases hk with h | h <;> {
        have hq : b = 4 * ((b / 2) / 2) + 1 ∨ b = 4 * ((b / 2) / 2) + 3 := by omega
        rcases hq with hq | hq <;> rw [hq] <;> ring_nf <;> omega
      }
    have hc_odd : c % 2 = 1 := by
      have hc2_odd : c ^ 2 % 2 = 1 := by
        have : c ^ 2 = 2 * a ^ 2 - b ^ 2 := by linarith
        omega
      have hmod : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases hmod with h | h
      · exfalso
        rcases Int.dvd_of_emod_eq_zero h with ⟨c', rfl⟩
        have : (2 * c') ^ 2 % 2 = 0 := by ring_nf; omega
        omega
      · exact h
    have hc_sq_mod8 : c ^ 2 % 8 = 1 := by
      have hq : c = 4 * (c / 4) + 1 ∨ c = 4 * (c / 4) + 3 := by omega
      rcases hq with hq | hq <;> rw [hq] <;> ring_nf <;> omega
    have ha2_mod4 : a ^ 2 % 4 = 1 := by
      have hsum : 2 * a ^ 2 = b ^ 2 + c ^ 2 := by linarith
      omega
    have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases hmod with h | h
    · exfalso
      rcases Int.dvd_of_emod_eq_zero h with ⟨a', rfl⟩
      have : (2 * a') ^ 2 % 4 = 0 := by ring_nf; omega
      omega
    · exact h
  exact ⟨ha_odd, hb_odd⟩

private lemma mod2_odd_sq {x : ℤ} (hx : x % 2 = 1) : x ^ 2 % 2 = 1 := by
  have : x = 2 * (x / 2) + 1 := by omega
  rw [this]; ring_nf; omega

private lemma mod8_odd_sq {x : ℤ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have hq : x = 4 * (x / 4) + 1 ∨ x = 4 * (x / 4) + 3 := by omega
  rcases hq with hq | hq <;> rw [hq] <;> ring_nf <;> omega

private lemma impar_ne_cero {x : ℤ} (hx : x % 2 = 1) : x ≠ 0 := by omega

private lemma no_cuadrado_con_signo_entre {x r : ℤ}
    (hr : 0 ≤ r) (h1 : r ^ 2 < |x|) (h2 : |x| < (r + 1) ^ 2) :
    ¬ EsCuadradoConSigno x := by
  rintro ⟨k, hk | hk⟩
  · have habs : |x| = k ^ 2 := by rw [hk, abs_of_nonneg (sq_nonneg k)]
    rw [habs] at h1 h2
    have hlt1 : r < |k| := by nlinarith [sq_abs k, abs_nonneg k]
    have hlt2 : |k| < r + 1 := by nlinarith [sq_abs k, abs_nonneg k]
    omega
  · have habs : |x| = k ^ 2 := by
      rw [hk, abs_neg, abs_of_nonneg (sq_nonneg k)]
    rw [habs] at h1 h2
    have hlt1 : r < |k| := by nlinarith [sq_abs k, abs_nonneg k]
    have hlt2 : |k| < r + 1 := by nlinarith [sq_abs k, abs_nonneg k]
    omega

/-- **Teorema 1 (Sección 8.150 — #1529) — Familia paramétrica `F_{MILO-7/9}` en geometría `T4`:**
Para toda tupla de enteros positivos `(a, b, c, d)` con `a ≠ b`, `gcd(a, b) = 1`, `2a² - b² = c²`
y `a² + 8b² = d²`, la matriz `matrizT4 a b` satisface universalmente:
(1) las 8 sumas mágicas iguales a `12 a² b²`;
(2) 7 cuadrados con signo exactos (`+5` positivos y `-2` negativos) en geometría `T4` (`3 T2 + 1 T0`,
    centro cuadrado positivo `+(2ab)²`, lados opuestos `c10, c12` libres, estrictamente distinta de AB1);
(3) las 9 entradas son no nulas y distintas dos a dos;
(4) primitividad automática (`gcd = 1`);
(5) bloqueo modular mod 8 en las dos casillas restantes: `c10 ≡ 7 (mod 8)` (nunca `+z²`) y
    `c12 ≡ 1 (mod 8)` (nunca `-z²`). -/
theorem familia_parametrica_7de9_T4_magica_distinta_primitiva_8_150
    {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hcop : Nat.Coprime a.natAbs b.natAbs)
    (hc : 2 * a ^ 2 - b ^ 2 = c ^ 2) (hd : a ^ 2 + 8 * b ^ 2 = d ^ 2) :
    let M := matrizT4 a b
    EsMagica M ∧
    TieneSieteCuadradosT4 M ∧
    NueveNoNulas M ∧
    NueveDistintas M ∧
    EsPrimitiva M ∧
    (¬ ∃ r : ℤ, M.c10 = r ^ 2) ∧
    (¬ ∃ r : ℤ, M.c12 = -(r ^ 2)) := by
  intro M
  have ⟨ha_odd, hb_odd⟩ := paridad_ab_de_2a2_sub_b2_eq_c2 hcop hc
  have ha2_m8 : a ^ 2 % 8 = 1 := mod8_odd_sq ha_odd
  have hb2_m8 : b ^ 2 % 8 = 1 := mod8_odd_sq hb_odd
  have ha4_m8 : a ^ 4 % 8 = 1 := by
    have : a ^ 4 = (a ^ 2) ^ 2 := by ring
    rw [this]; exact mod8_odd_sq (by omega)
  have hb4_m8 : b ^ 4 % 8 = 1 := by
    have : b ^ 4 = (b ^ 2) ^ 2 := by ring
    rw [this]; exact mod8_odd_sq (by omega)
  have hab2_m8 : (a ^ 2 * b ^ 2) % 8 = 1 := by
    have : a ^ 2 * b ^ 2 = (a * b) ^ 2 := by ring
    rw [this]
    have hab_odd : (a * b) % 2 = 1 := by
      have h1 : a = 2 * (a / 2) + 1 := by omega
      have h2 : b = 2 * (b / 2) + 1 := by omega
      rw [h1, h2]; ring_nf; omega
    exact mod8_odd_sq hab_odd
  -- (1) Las 8 sumas mágicas
  have hMag : EsMagica M := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [M, matrizT4] <;> ring
  -- (2) Los 7 cuadrados con signo en geometría T4
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0] at hc; omega
  have hd_ne : d ≠ 0 := by nlinarith
  have hSiete : TieneSieteCuadradosT4 M := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨2 * b * c, mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hb)) hc_ne, by
        dsimp [M, matrizT4]; linear_combination 4 * b ^ 2 * hc⟩
    · exact ⟨a ^ 2 + 2 * b ^ 2, by nlinarith, by dsimp [M, matrizT4]⟩
    · exact ⟨a ^ 2, by nlinarith, by dsimp [M, matrizT4]; ring⟩
    · exact ⟨2 * a * b, by nlinarith, by dsimp [M, matrizT4]; ring⟩
    · exact ⟨a * d, mul_ne_zero (ne_of_gt ha) hd_ne, by
        dsimp [M, matrizT4]; linear_combination a ^ 2 * hd⟩
    · exact ⟨a ^ 2 - 2 * b ^ 2, by omega, by dsimp [M, matrizT4]⟩
    · exact ⟨2 * b ^ 2, by nlinarith, by dsimp [M, matrizT4]; ring⟩
  -- Identidades auxiliares de paridad/módulo 8 con a²b² agrupado
  have hc10_m8 : M.c10 % 8 = 7 := by
    have : M.c10 = -(a ^ 4 + 4 * (a ^ 2 * b ^ 2) - 4 * b ^ 4) := by dsimp [M, matrizT4]; ring
    rw [this]; omega
  have hc12_m8 : M.c12 % 8 = 1 := by
    have : M.c12 = a ^ 4 + 12 * (a ^ 2 * b ^ 2) - 4 * b ^ 4 := by dsimp [M, matrizT4]; ring
    rw [this]; omega
  -- (3) Nueve no nulas
  have hNoNulas : NueveNoNulas M := by
    dsimp [NueveNoNulas, M, matrizT4]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : 4 * b ^ 2 * (2 * a ^ 2 - b ^ 2) = (2 * b * c) ^ 2 := by
        linear_combination 4 * b ^ 2 * hc
      rw [this]; exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hb)) hc_ne)
    · positivity
    · have : 0 < a ^ 4 := by positivity
      linarith
    · intro h0; dsimp [M, matrizT4] at hc10_m8; omega
    · positivity
    · intro h0; dsimp [M, matrizT4] at hc12_m8; omega
    · positivity
    · have hne : a ^ 2 - 2 * b ^ 2 ≠ 0 := by omega
      have hsq : 0 < (a ^ 2 - 2 * b ^ 2) ^ 2 := sq_pos_of_ne_zero hne
      linarith
    · positivity
  -- (4) Nueve distintas dos a dos (6 patrones exactos)
  have hP1 : 4 * b ^ 2 * (a - b) * (a + b) ≠ 0 := by
    have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
    have h2 : a + b ≠ 0 := by linarith
    have h3 : 4 * b ^ 2 ≠ 0 := by nlinarith
    exact mul_ne_zero (mul_ne_zero h3 h1) h2
  have hP2 : a ^ 2 * (a ^ 2 + 4 * b ^ 2) > 0 := by positivity
  have hP3 : (a ^ 2 - 2 * a * b + 2 * b ^ 2) * (a ^ 2 + 2 * a * b + 2 * b ^ 2) > 0 := by
    have h1 : a ^ 2 - 2 * a * b + 2 * b ^ 2 = (a - b) ^ 2 + b ^ 2 := by ring
    have h2 : a ^ 2 + 2 * a * b + 2 * b ^ 2 = (a + b) ^ 2 + b ^ 2 := by ring
    rw [h1, h2]; nlinarith
  have hP4 : a ^ 4 + 2 * a ^ 2 * b ^ 2 + 2 * b ^ 4 > 0 := by positivity
  have hP5 : a ^ 4 - 4 * a ^ 2 * b ^ 2 + 8 * b ^ 4 > 0 := by
    have : a ^ 4 - 4 * a ^ 2 * b ^ 2 + 8 * b ^ 4 = (a ^ 2 - 2 * b ^ 2) ^ 2 + 4 * b ^ 4 := by ring
    rw [this]; nlinarith
  have hO1 : a ^ 4 + 8 * a ^ 2 * b ^ 2 - 4 * b ^ 4 ≠ 0 := by
    have : a ^ 4 + 8 * a ^ 2 * b ^ 2 - 4 * b ^ 4 = a ^ 4 + 8 * (a ^ 2 * b ^ 2) - 4 * b ^ 4 := by ring
    rw [this]; omega
  have hO2 : a ^ 4 + 12 * a ^ 2 * b ^ 2 - 8 * b ^ 4 ≠ 0 := by
    have : a ^ 4 + 12 * a ^ 2 * b ^ 2 - 8 * b ^ 4 = a ^ 4 + 12 * (a ^ 2 * b ^ 2) - 8 * b ^ 4 := by ring
    rw [this]; omega
  have hO3 : a ^ 4 + 6 * a ^ 2 * b ^ 2 - 2 * b ^ 4 ≠ 0 := by
    have : a ^ 4 + 6 * a ^ 2 * b ^ 2 - 2 * b ^ 4 = a ^ 4 + 6 * (a ^ 2 * b ^ 2) - 2 * b ^ 4 := by ring
    rw [this]; omega
  have hDist : NueveDistintas M := by
    dsimp [NueveDistintas, M, matrizT4]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_,
            ?_, ?_, ?_,
            ?_, ?_,
            ?_⟩
    · intro h; apply ne_of_gt hP5; linarith
    · intro h; apply hO1; linarith
    · intro h; apply hO2; linarith
    · intro h; apply hP1; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply ne_of_gt hP3; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply hP1; linarith
    · intro h; apply ne_of_gt hP4; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply ne_of_gt hP3; linarith
    · intro h; apply hP1; linarith
    · intro h; apply hP1; linarith
    · intro h; apply ne_of_gt hP3; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply hP1; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply hO3; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply hP1; linarith
    · intro h; apply ne_of_gt hP3; linarith
    · intro h; apply hO1; linarith
    · intro h; apply hO1; linarith
    · intro h; apply hO3; linarith
    · intro h; apply hP1; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply hO1; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply ne_of_gt hP3; linarith
    · intro h; apply hP1; linarith
    · intro h; apply hP1; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply hO2; linarith
    · intro h; apply ne_of_gt hP4; linarith
    · intro h; apply hO1; linarith
    · intro h; apply ne_of_gt hP5; linarith
  -- (5) Primitividad automática: gcd(|c02|, |c22|) = gcd(a⁴, 4 b⁴) = 1
  have hPrim : EsPrimitiva M := by
    intro g _ _ hg02 _ _ _ _ _ hg22
    have h02 : M.c02.natAbs = a.natAbs ^ 4 := by
      dsimp [M, matrizT4]
      rw [Int.natAbs_neg, Int.natAbs_pow]
    have h22 : M.c22.natAbs = 4 * b.natAbs ^ 4 := by
      dsimp [M, matrizT4]
      rw [Int.natAbs_mul, Int.natAbs_pow]
      rfl
    rw [h02] at hg02
    rw [h22] at hg22
    have ha_cop2 : Nat.Coprime a.natAbs 2 := by
      rw [Nat.coprime_comm]
      exact (Nat.prime_two.coprime_iff_not_dvd).2 (by omega)
    have ha_cop4 : Nat.Coprime a.natAbs 4 := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this]; exact ha_cop2.pow_right 2
    have ha_cop_4b4 : Nat.Coprime (a.natAbs ^ 4) (4 * b.natAbs ^ 4) :=
      (ha_cop4.mul_right (hcop.pow_right 4)).pow_left 4
    have hgdvd1 : g ∣ 1 := by
      rw [← ha_cop_4b4.gcd_eq_one]
      exact Nat.dvd_gcd hg02 hg22
    exact Nat.dvd_one.mp hgdvd1
  -- (6) Bloqueo modular mod 8 en c10 y c12
  have hc10_not_pos : ¬ ∃ r : ℤ, M.c10 = r ^ 2 := by
    rintro ⟨r, hr⟩
    have hr_m8 : r ^ 2 % 8 = 0 ∨ r ^ 2 % 8 = 1 ∨ r ^ 2 % 8 = 4 := by
      have hq : r % 8 = 0 ∨ r % 8 = 1 ∨ r % 8 = 2 ∨ r % 8 = 3 ∨
                r % 8 = 4 ∨ r % 8 = 5 ∨ r % 8 = 6 ∨ r % 8 = 7 := by omega
      rcases hq with h | h | h | h | h | h | h | h <;>
        { have : r = 8 * (r / 8) + r % 8 := by omega
          rw [this, h]; ring_nf; omega }
    omega
  have hc12_not_neg : ¬ ∃ r : ℤ, M.c12 = -(r ^ 2) := by
    rintro ⟨r, hr⟩
    have hr_m8 : (-(r ^ 2)) % 8 = 0 ∨ (-(r ^ 2)) % 8 = 7 ∨ (-(r ^ 2)) % 8 = 4 := by
      have hq : r % 8 = 0 ∨ r % 8 = 1 ∨ r % 8 = 2 ∨ r % 8 = 3 ∨
                r % 8 = 4 ∨ r % 8 = 5 ∨ r % 8 = 6 ∨ r % 8 = 7 := by omega
      rcases hq with h | h | h | h | h | h | h | h <;>
        { have : r = 8 * (r / 8) + r % 8 := by omega
          rw [this, h]; ring_nf; omega }
    omega
  exact ⟨hMag, hSiete, hNoNulas, hDist, hPrim, hc10_not_pos, hc12_not_neg⟩

/-! ### Parte 2: Torre entera sin cancelación en `E_{MILO}: Y² = t(t-16)(t-17)` -/

/-- Estado entero `(r, s, z, w)` de la torre de duplicación en `E_{MILO}`. -/
structure PasoTorre where
  r : ℕ
  s : ℕ
  z : ℕ
  w : ℕ

/-- Recurrencia exacta de duplicación a partir de `(13, 5, 4, 3)` (punto `2P = (169/9, -260/27)`). -/
def pasoTorre : ℕ → PasoTorre
  | 0 => ⟨13, 5, 4, 3⟩
  | k + 1 =>
    let p := pasoTorre k
    let R : ℤ := (p.r : ℤ) ^ 4 - 272 * (p.w : ℤ) ^ 4
    let S : ℤ := (p.r : ℤ) ^ 4 - 32 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 + 272 * (p.w : ℤ) ^ 4
    let Z : ℤ := (p.r : ℤ) ^ 4 - 34 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 + 272 * (p.w : ℤ) ^ 4
    ⟨R.natAbs, S.natAbs, Z.natAbs, 2 * p.r * p.s * p.z * p.w⟩

private lemma natAbs_mod2_odd {x : ℤ} (hx : x % 2 = 1) : x.natAbs % 2 = 1 := by omega

private lemma natAbs_not_dvd17 {x : ℤ} (hx : x % 17 ≠ 0) : x.natAbs % 17 ≠ 0 := by omega

private lemma pow4_not_dvd17 {n : ℕ} (hn : n % 17 ≠ 0) : (n : ℤ) ^ 4 % 17 ≠ 0 := by
  intro h
  have h17 : (17 : ℤ) ∣ (n : ℤ) ^ 4 := Int.dvd_of_emod_eq_zero h
  have h17_nat : 17 ∣ n ^ 4 := by exact_mod_cast h17
  have hp17 : Nat.Prime 17 := by decide
  have h17_n : 17 ∣ n := hp17.dvd_of_dvd_pow h17_nat
  omega

/-- **Teorema 2 (Sección 8.150 — #1530) — Torre de duplicación sin cancelación en `E_{MILO}`:**
Para todo `k : ℕ`, el estado `(r_k, s_k, z_k, w_k) = pasoTorre k` satisface exactamente:
`s_k² = z_k² + w_k²`, `r_k² = s_k² + 16 w_k²`, `r_k` impar, `17 ∤ r_k`, `r_k, s_k, z_k > 0`,
coprimalidad exacta sin cancelación `gcd(r_k, w_k) = 1` y crecimiento exponencial `3 · 2^k ≤ w_k`. -/
theorem torre_duplicacion_sin_cancelacion_E_MILO_8_150 (k : ℕ) :
    let p := pasoTorre k
    p.s ^ 2 = p.z ^ 2 + p.w ^ 2 ∧
    p.r ^ 2 = p.s ^ 2 + 16 * p.w ^ 2 ∧
    p.r % 2 = 1 ∧
    p.r % 17 ≠ 0 ∧
    0 < p.r ∧ 0 < p.s ∧ 0 < p.z ∧
    3 * 2 ^ k ≤ p.w ∧
    Nat.Coprime p.r p.w := by
  induction k with
  | zero =>
    dsimp [pasoTorre]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num, by norm_num, by norm_num,
            coprime_of_bezout 1 (-4) (by norm_num)⟩
  | succ k ih =>
    rcases ih with ⟨hs_eq, hr_eq, hr_odd, hr_17, hr_pos, hs_pos, hz_pos, hw_ge, hcop_rw⟩
    dsimp [pasoTorre]
    set p := pasoTorre k
    set R : ℤ := (p.r : ℤ) ^ 4 - 272 * (p.w : ℤ) ^ 4
    set S : ℤ := (p.r : ℤ) ^ 4 - 32 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 + 272 * (p.w : ℤ) ^ 4
    set Z : ℤ := (p.r : ℤ) ^ 4 - 34 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 + 272 * (p.w : ℤ) ^ 4
    have hs_eqZ : (p.s : ℤ) ^ 2 = (p.z : ℤ) ^ 2 + (p.w : ℤ) ^ 2 := by exact_mod_cast hs_eq
    have hr_eqZ : (p.r : ℤ) ^ 2 = (p.s : ℤ) ^ 2 + 16 * (p.w : ℤ) ^ 2 := by exact_mod_cast hr_eq
    have hrz_eqZ : (p.r : ℤ) ^ 2 = (p.z : ℤ) ^ 2 + 17 * (p.w : ℤ) ^ 2 := by linarith
    have hs_next : S.natAbs ^ 2 = Z.natAbs ^ 2 + (2 * p.r * p.s * p.z * p.w) ^ 2 := by
      zify
      rw [sq_abs, sq_abs]
      dsimp [S, Z]
      have h1 : (p.r : ℤ) ^ 2 * (p.s : ℤ) ^ 2 * (p.z : ℤ) ^ 2 =
          (p.r : ℤ) ^ 2 * ((p.r : ℤ) ^ 2 - 16 * (p.w : ℤ) ^ 2) *
          ((p.r : ℤ) ^ 2 - 17 * (p.w : ℤ) ^ 2) := by
        have hA : (p.s : ℤ) ^ 2 = (p.r : ℤ) ^ 2 - 16 * (p.w : ℤ) ^ 2 := by linarith
        have hB : (p.z : ℤ) ^ 2 = (p.r : ℤ) ^ 2 - 17 * (p.w : ℤ) ^ 2 := by linarith
        rw [hA, hB]
      linear_combination -4 * (p.w : ℤ) ^ 2 * h1
    have hr_next : R.natAbs ^ 2 = S.natAbs ^ 2 + 16 * (2 * p.r * p.s * p.z * p.w) ^ 2 := by
      zify
      rw [sq_abs, sq_abs]
      dsimp [R, S]
      have h1 : (p.r : ℤ) ^ 2 * (p.s : ℤ) ^ 2 * (p.z : ℤ) ^ 2 =
          (p.r : ℤ) ^ 2 * ((p.r : ℤ) ^ 2 - 16 * (p.w : ℤ) ^ 2) *
          ((p.r : ℤ) ^ 2 - 17 * (p.w : ℤ) ^ 2) := by
        have hA : (p.s : ℤ) ^ 2 = (p.r : ℤ) ^ 2 - 16 * (p.w : ℤ) ^ 2 := by linarith
        have hB : (p.z : ℤ) ^ 2 = (p.r : ℤ) ^ 2 - 17 * (p.w : ℤ) ^ 2 := by linarith
        rw [hA, hB]
      linear_combination -64 * (p.w : ℤ) ^ 2 * h1
    have hr4_odd : ((p.r : ℤ) ^ 4) % 2 = 1 := by
      have h1 : (p.r : ℤ) % 2 = 1 := by omega
      have h2 : ((p.r : ℤ) ^ 2) % 2 = 1 := mod2_odd_sq h1
      have : (p.r : ℤ) ^ 4 = ((p.r : ℤ) ^ 2) ^ 2 := by ring
      rw [this]; exact mod2_odd_sq h2
    have hR_odd : R.natAbs % 2 = 1 := natAbs_mod2_odd (by
      have : R = (p.r : ℤ) ^ 4 - 2 * (136 * (p.w : ℤ) ^ 4) := by dsimp [R]; ring
      rw [this]; omega)
    have hS_odd : S.natAbs % 2 = 1 := natAbs_mod2_odd (by
      have : S = (p.r : ℤ) ^ 4 - 2 * (16 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 - 136 * (p.w : ℤ) ^ 4) := by dsimp [S]; ring
      rw [this]; omega)
    have hZ_odd : Z.natAbs % 2 = 1 := natAbs_mod2_odd (by
      have : Z = (p.r : ℤ) ^ 4 - 2 * (17 * (p.r : ℤ) ^ 2 * (p.w : ℤ) ^ 2 - 136 * (p.w : ℤ) ^ 4) := by dsimp [Z]; ring
      rw [this]; omega)
    have hR_17 : R.natAbs % 17 ≠ 0 := by
      apply natAbs_not_dvd17
      have h4 := pow4_not_dvd17 hr_17
      dsimp [R]
      have : 272 * (p.w : ℤ) ^ 4 = 17 * (16 * (p.w : ℤ) ^ 4) := by ring
      omega
    have hw_next : 3 * 2 ^ (k + 1) ≤ 2 * p.r * p.s * p.z * p.w := by
      have hprod : 1 ≤ p.r * p.s * p.z := by
        have h1 : 1 ≤ p.r * p.s := Nat.mul_pos hr_pos hs_pos
        exact Nat.mul_pos h1 hz_pos
      calc
        3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by ring
        _ ≤ 2 * p.w := by omega
        _ ≤ 2 * (p.r * p.s * p.z) * p.w := by nlinarith
        _ = 2 * p.r * p.s * p.z * p.w := by ring
    have hcop_next : Nat.Coprime R.natAbs (2 * p.r * p.s * p.z * p.w) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      obtain ⟨q, hq_prime, hq_dvd_gcd⟩ := Nat.exists_prime_and_dvd hne1
      have hqR : q ∣ R.natAbs := dvd_trans hq_dvd_gcd (Nat.gcd_dvd_left _ _)
      have hqW : q ∣ 2 * p.r * p.s * p.z * p.w := dvd_trans hq_dvd_gcd (Nat.gcd_dvd_right _ _)
      have hq_ne2 : q ≠ 2 := by
        intro h2; rw [h2] at hqR; omega
      have hq_ne17 : q ≠ 17 := by
        intro h17; rw [h17] at hqR; omega
      have hq_dvd_RZ : (q : ℤ) ∣ R := Int.natCast_dvd.mpr hqR
      have hq_not_w : ¬ (q ∣ p.w) := by
        intro hqw
        have hqwZ : (q : ℤ) ∣ (p.w : ℤ) := Int.natCast_dvd_natCast.mpr hqw
        have hqr4 : (q : ℤ) ∣ (p.r : ℤ) ^ 4 := by
          have : (p.r : ℤ) ^ 4 = R + 272 * (p.w : ℤ) ^ 4 := by dsimp [R]; ring
          rw [this]
          exact dvd_add hq_dvd_RZ (dvd_mul_of_dvd_right (dvd_pow hqwZ (by norm_num)) _)
        have hqr4_nat : q ∣ p.r ^ 4 := by exact_mod_cast hqr4
        have hqr : q ∣ p.r := hq_prime.dvd_of_dvd_pow hqr4_nat
        have hq1 : q ∣ 1 := by
          rw [← hcop_rw.gcd_eq_one]; exact Nat.dvd_gcd hqr hqw
        exact hq_prime.ne_one (Nat.dvd_one.mp hq1)
      have hq_cases : q ∣ 2 ∨ q ∣ p.r ∨ q ∣ p.s ∨ q ∣ p.z ∨ q ∣ p.w := by
        rcases hq_prime.dvd_mul.mp hqW with h1 | h5
        · rcases hq_prime.dvd_mul.mp h1 with h2 | h4
          · rcases hq_prime.dvd_mul.mp h2 with h3 | h3'
            · rcases hq_prime.dvd_mul.mp h3 with h0 | h0'
              · exact Or.inl h0
              · exact Or.inr (Or.inl h0')
            · exact Or.inr (Or.inr (Or.inl h3'))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
      rcases hq_cases with hq2 | hqr | hqs | hqz | hqw
      · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp hq2)
      · have hqrZ : (q : ℤ) ∣ (p.r : ℤ) := Int.natCast_dvd_natCast.mpr hqr
        have hq272 : (q : ℤ) ∣ 272 * (p.w : ℤ) ^ 4 := by
          have : 272 * (p.w : ℤ) ^ 4 = (p.r : ℤ) ^ 4 - R := by dsimp [R]; ring
          rw [this]; exact dvd_sub (dvd_pow hqrZ (by norm_num)) hq_dvd_RZ
        have hq272_nat : q ∣ 272 * p.w ^ 4 := by exact_mod_cast hq272
        rcases hq_prime.dvd_mul.mp hq272_nat with hq_c | hq_w4
        · have : 272 = 2 ^ 4 * 17 := by norm_num
          rw [this] at hq_c
          rcases hq_prime.dvd_mul.mp hq_c with hq16 | hq17
          · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp
              (hq_prime.dvd_of_dvd_pow hq16))
          · exact hq_ne17 ((Nat.prime_dvd_prime_iff_eq hq_prime (by decide)).mp hq17)
        · exact hq_not_w (hq_prime.dvd_of_dvd_pow hq_w4)
      · have hqsZ : (q : ℤ) ∣ (p.s : ℤ) := Int.natCast_dvd_natCast.mpr hqs
        have hq16w : (q : ℤ) ∣ 16 * (p.w : ℤ) ^ 4 := by
          have hid : 16 * (p.w : ℤ) ^ 4 =
              (p.s : ℤ) ^ 2 * ((p.r : ℤ) ^ 2 + 16 * (p.w : ℤ) ^ 2) - R := by
            dsimp [R]; linear_combination ((p.r : ℤ) ^ 2 + 16 * (p.w : ℤ) ^ 2) * hr_eqZ
          rw [hid]
          exact dvd_sub (dvd_mul_of_dvd_left (dvd_pow hqsZ (by norm_num)) _) hq_dvd_RZ
        have hq16w_nat : q ∣ 2 ^ 4 * p.w ^ 4 := by exact_mod_cast hq16w
        rcases hq_prime.dvd_mul.mp hq16w_nat with hq16 | hqw4
        · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp
            (hq_prime.dvd_of_dvd_pow hq16))
        · exact hq_not_w (hq_prime.dvd_of_dvd_pow hqw4)
      · have hqzZ : (q : ℤ) ∣ (p.z : ℤ) := Int.natCast_dvd_natCast.mpr hqz
        have hq17w : (q : ℤ) ∣ 17 * (p.w : ℤ) ^ 4 := by
          have hid : 17 * (p.w : ℤ) ^ 4 =
              R - (p.z : ℤ) ^ 2 * ((p.r : ℤ) ^ 2 + 17 * (p.w : ℤ) ^ 2) := by
            dsimp [R]; linear_combination -((p.r : ℤ) ^ 2 + 17 * (p.w : ℤ) ^ 2) * hrz_eqZ
          rw [hid]
          exact dvd_sub hq_dvd_RZ (dvd_mul_of_dvd_left (dvd_pow hqzZ (by norm_num)) _)
        have hq17w_nat : q ∣ 17 * p.w ^ 4 := by exact_mod_cast hq17w
        rcases hq_prime.dvd_mul.mp hq17w_nat with hq17 | hqw4
        · exact hq_ne17 ((Nat.prime_dvd_prime_iff_eq hq_prime (by decide)).mp hq17)
        · exact hq_not_w (hq_prime.dvd_of_dvd_pow hqw4)
      · exact hq_not_w hqw
    exact ⟨hs_next, hr_next, hR_odd, hR_17, by omega, by omega, by omega, hw_next, hcop_next⟩

/-! ### Parte 3: Teorema Maestro de Infinitud de la Familia `F_{MILO-7/9}` -/

private lemma pow4_gt_nat (N : ℕ) : N < 4 ^ N := by
  induction N with
  | zero => norm_num
  | succ k ih =>
    have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
    calc
      k + 1 ≤ 4 ^ k := ih
      _ < 4 * 4 ^ k := by omega
      _ = 4 ^ (k + 1) := by ring

private lemma puente_polinomico_ABCD {r s z w : ℤ}
    (hr : 0 < r) (hs : 0 < s) (hz : 0 < z) (hw : 0 < w)
    (hs2 : s ^ 2 = z ^ 2 + w ^ 2) (hr2 : r ^ 2 = z ^ 2 + 17 * w ^ 2) :
    ∃ A B C D : ℤ,
      0 < A ∧
      2 * A ^ 2 - B ^ 2 = C ^ 2 ∧
      A ^ 2 + 8 * B ^ 2 = D ^ 2 ∧
      0 < 2 * A + B + C ∧
      r ^ 2 * (2 * A + B + C) = w ^ 2 * (2 * (17 * A + 8 * C + 3 * D)) := by
  let A : ℤ := 48 * r * s * w ^ 3 * z + 153 * w ^ 6 + 307 * w ^ 4 * z ^ 2 + 27 * w ^ 2 * z ^ 4 + z ^ 6
  let B : ℤ := -6 * r * s * w ^ 3 * z - 6 * r * s * w * z ^ 3 + 153 * w ^ 6 + w ^ 4 * z ^ 2 - 25 * w ^ 2 * z ^ 4 - z ^ 6
  let C : ℤ := 102 * r * s * w ^ 3 * z + 6 * r * s * w * z ^ 3 + 153 * w ^ 6 + 289 * w ^ 4 * z ^ 2 + 7 * w ^ 2 * z ^ 4 - z ^ 6
  let D : ℤ := 16 * r * s * w * z ^ 3 + 459 * w ^ 6 + 153 * w ^ 4 * z ^ 2 + 81 * w ^ 2 * z ^ 4 + 3 * z ^ 6
  have hrs_sq : (r * s) ^ 2 = (z ^ 2 + 17 * w ^ 2) * (z ^ 2 + w ^ 2) := by
    calc (r * s) ^ 2 = r ^ 2 * s ^ 2 := by ring
      _ = (z ^ 2 + 17 * w ^ 2) * (z ^ 2 + w ^ 2) := by rw [hr2, hs2]
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hEqC : 2 * A ^ 2 - B ^ 2 = C ^ 2 := by
    dsimp [A, B, C]
    linear_combination -72 * w ^ 2 * z ^ 2 * (9 * w ^ 2 + z ^ 2) ^ 2 * hrs_sq
  have hEqD : A ^ 2 + 8 * B ^ 2 = D ^ 2 := by
    dsimp [A, B, D]
    linear_combination 32 * w ^ 2 * z ^ 2 * (9 * w ^ 2 + z ^ 2) ^ 2 * hrs_sq
  have hDen_eq : 2 * A + B + C =
      4 * w ^ 2 * (48 * r * s * w * z + 153 * w ^ 4 + 226 * w ^ 2 * z ^ 2 + 9 * z ^ 4) := by
    dsimp [A, B, C]; ring
  have hDen_pos : 0 < 2 * A + B + C := by rw [hDen_eq]; positivity
  have hBack : r ^ 2 * (2 * A + B + C) = w ^ 2 * (2 * (17 * A + 8 * C + 3 * D)) := by
    rw [hr2]; dsimp [A, B, C, D]; ring
  exact ⟨A, B, C, D, hA_pos, hEqC, hEqD, hDen_pos, hBack⟩

/-- **Teorema 3 (Sección 8.150 — #1531) — Infinitud formal de la familia `F_{MILO-7/9}`:**
Para todo umbral arbitrario `N : ℕ`, existe una tupla coprima de enteros positivos `(a, b, c, d)`
con `a > N`, `a ≠ b`, `2a² - b² = c²` y `a² + 8b² = d²` tal que `matrizT4 a b` es un cuadrado
mágico 3×3 primitivo (`gcd = 1`), con las 8 sumas iguales, 9 entradas no nulas y distintas,
centro cuadrado `E = 4 a² b² > 4 N²` y al menos 7 cuadrados con signo (`+5 / -2`) en geometría `T4`
(estrictamente distinta de AB1). En particular, existen infinitas órbitas diédricas/de escala
primitivas dos a dos distintas. -/
theorem infinitud_familia_7de9_T4_primitiva_8_150 (N : ℕ) :
    ∃ a b c d : ℤ,
      (N : ℤ) < a ∧ 0 < b ∧ a ≠ b ∧
      Nat.Coprime a.natAbs b.natAbs ∧
      2 * a ^ 2 - b ^ 2 = c ^ 2 ∧
      a ^ 2 + 8 * b ^ 2 = d ^ 2 ∧
      let M := matrizT4 a b
      4 * (N : ℤ) ^ 2 < M.c11 ∧
      EsMagica M ∧
      TieneSieteCuadradosT4 M ∧
      NueveNoNulas M ∧
      NueveDistintas M ∧
      EsPrimitiva M := by
  have hT := torre_duplicacion_sin_cancelacion_E_MILO_8_150 N
  set p := pasoTorre N
  rcases hT with ⟨hs_eq, hr_eq, _, _, hr_pos, hs_pos, hz_pos, hw_ge, hcop_rw⟩
  set r : ℤ := (p.r : ℤ)
  set s : ℤ := (p.s : ℤ)
  set z : ℤ := (p.z : ℤ)
  set w : ℤ := (p.w : ℤ)
  have hr_posZ : 0 < r := Nat.cast_pos.mpr hr_pos
  have hs_posZ : 0 < s := Nat.cast_pos.mpr hs_pos
  have hz_posZ : 0 < z := Nat.cast_pos.mpr hz_pos
  have hw_posZ : 0 < w := by
    have : 0 < p.w := lt_of_lt_of_le (by positivity) hw_ge
    exact Nat.cast_pos.mpr this
  have hs2 : s ^ 2 = z ^ 2 + w ^ 2 := by dsimp [s, z, w]; exact_mod_cast hs_eq
  have hr2 : r ^ 2 = z ^ 2 + 17 * w ^ 2 := by
    have h1 : r ^ 2 = s ^ 2 + 16 * w ^ 2 := by dsimp [r, s, w]; exact_mod_cast hr_eq
    linarith
  obtain ⟨A, B, C, D, hA_pos, hEqC, hEqD, hDen_pos, hBack⟩ :=
    puente_polinomico_ABCD hr_posZ hs_posZ hz_posZ hw_posZ hs2 hr2
  -- Reducción por g = gcd(A, |B|)
  set g : ℕ := Nat.gcd A.natAbs B.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (ne_of_gt hA_pos))
  have hgZ_pos : (0 : ℤ) < (g : ℤ) := Nat.cast_pos.mpr hg_pos
  have hgA : (g : ℤ) ∣ A := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hgB : (g : ℤ) ∣ B := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  rcases hgA with ⟨a, ha_eq⟩
  rcases hgB with ⟨b_s, hb_eq⟩
  have hgC : (g : ℤ) ∣ C := by
    have hg2C2 : (g : ℤ) ^ 2 ∣ C ^ 2 := by
      refine ⟨2 * a ^ 2 - b_s ^ 2, ?_⟩
      rw [← hEqC, ha_eq, hb_eq]; ring
    have hg2C2_nat : g ^ 2 ∣ C.natAbs ^ 2 := by
      rw [← Int.natAbs_pow]
      exact Int.natCast_dvd.mp (by push_cast; exact hg2C2)
    have hgC_nat : g ∣ C.natAbs := (Nat.pow_dvd_pow_iff (by norm_num)).mp hg2C2_nat
    exact Int.natCast_dvd.mpr hgC_nat
  have hgD : (g : ℤ) ∣ D := by
    have hg2D2 : (g : ℤ) ^ 2 ∣ D ^ 2 := by
      refine ⟨a ^ 2 + 8 * b_s ^ 2, ?_⟩
      rw [← hEqD, ha_eq, hb_eq]; ring
    have hg2D2_nat : g ^ 2 ∣ D.natAbs ^ 2 := by
      rw [← Int.natAbs_pow]
      exact Int.natCast_dvd.mp (by push_cast; exact hg2D2)
    have hgD_nat : g ∣ D.natAbs := (Nat.pow_dvd_pow_iff (by norm_num)).mp hg2D2_nat
    exact Int.natCast_dvd.mpr hgD_nat
  rcases hgC with ⟨c_s, hc_eq⟩
  rcases hgD with ⟨d_s, hd_eq⟩
  have ha_pos : 0 < a := by nlinarith only [ha_eq, hA_pos, hgZ_pos]
  have hcop_ab : Nat.Coprime a.natAbs b_s.natAbs := by
    have hA_nat : A.natAbs = g * a.natAbs := by
      rw [ha_eq, Int.natAbs_mul, Int.natAbs_natCast]
    have hB_nat : B.natAbs = g * b_s.natAbs := by
      rw [hb_eq, Int.natAbs_mul, Int.natAbs_natCast]
    have hgcd_mul : g * Nat.gcd a.natAbs b_s.natAbs = g := by
      rw [← Nat.gcd_mul_left, ← hA_nat, ← hB_nat]
    have hgcd1 : Nat.gcd a.natAbs b_s.natAbs = 1 :=
      Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hgcd_mul)
    exact hgcd1
  have h2a2 : 2 * a ^ 2 - b_s ^ 2 = c_s ^ 2 := by
    have : (g : ℤ) ^ 2 * (2 * a ^ 2 - b_s ^ 2) = (g : ℤ) ^ 2 * c_s ^ 2 := by
      calc (g : ℤ) ^ 2 * (2 * a ^ 2 - b_s ^ 2)
          = 2 * ((g : ℤ) * a) ^ 2 - ((g : ℤ) * b_s) ^ 2 := by ring
        _ = 2 * A ^ 2 - B ^ 2 := by rw [← ha_eq, ← hb_eq]
        _ = C ^ 2 := hEqC
        _ = ((g : ℤ) * c_s) ^ 2 := by rw [hc_eq]
        _ = (g : ℤ) ^ 2 * c_s ^ 2 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hgZ_pos)) this
  have ha28 : a ^ 2 + 8 * b_s ^ 2 = d_s ^ 2 := by
    have : (g : ℤ) ^ 2 * (a ^ 2 + 8 * b_s ^ 2) = (g : ℤ) ^ 2 * d_s ^ 2 := by
      calc (g : ℤ) ^ 2 * (a ^ 2 + 8 * b_s ^ 2)
          = ((g : ℤ) * a) ^ 2 + 8 * ((g : ℤ) * b_s) ^ 2 := by ring
        _ = A ^ 2 + 8 * B ^ 2 := by rw [← ha_eq, ← hb_eq]
        _ = D ^ 2 := hEqD
        _ = ((g : ℤ) * d_s) ^ 2 := by rw [hd_eq]
        _ = (g : ℤ) ^ 2 * d_s ^ 2 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hgZ_pos)) this
  have hden_red_pos : 0 < 2 * a + b_s + c_s := by
    have hmul : (g : ℤ) * (2 * a + b_s + c_s) = 2 * A + B + C := by
      rw [ha_eq, hb_eq, hc_eq]; ring
    nlinarith only [hmul, hDen_pos, hgZ_pos]
  have hBack_red : r ^ 2 * (2 * a + b_s + c_s) = w ^ 2 * (2 * (17 * a + 8 * c_s + 3 * d_s)) := by
    have : (g : ℤ) * (r ^ 2 * (2 * a + b_s + c_s)) =
        (g : ℤ) * (w ^ 2 * (2 * (17 * a + 8 * c_s + 3 * d_s))) := by
      calc (g : ℤ) * (r ^ 2 * (2 * a + b_s + c_s))
          = r ^ 2 * (2 * ((g : ℤ) * a) + ((g : ℤ) * b_s) + ((g : ℤ) * c_s)) := by ring
        _ = r ^ 2 * (2 * A + B + C) := by rw [← ha_eq, ← hb_eq, ← hc_eq]
        _ = w ^ 2 * (2 * (17 * A + 8 * C + 3 * D)) := hBack
        _ = w ^ 2 * (2 * (17 * ((g : ℤ) * a) + 8 * ((g : ℤ) * c_s) + 3 * ((g : ℤ) * d_s))) := by
            rw [ha_eq, hc_eq, hd_eq]
        _ = (g : ℤ) * (w ^ 2 * (2 * (17 * a + 8 * c_s + 3 * d_s))) := by ring
    exact mul_left_cancel₀ (ne_of_gt hgZ_pos) this
  -- Divisibilidad w² ∣ (2a + b_s + c_s) desde gcd(r², w²) = 1
  have hw2_dvd_den : p.w ^ 2 ∣ (2 * a + b_s + c_s).natAbs := by
    have hcop_sq : Nat.Coprime (p.w ^ 2) (p.r ^ 2) := (hcop_rw.symm.pow_left 2).pow_right 2
    have hprod_dvd : p.w ^ 2 ∣ p.r ^ 2 * (2 * a + b_s + c_s).natAbs := by
      have hZ : (w ^ 2) ∣ r ^ 2 * (2 * a + b_s + c_s) := ⟨2 * (17 * a + 8 * c_s + 3 * d_s), hBack_red⟩
      have hN : (w ^ 2).natAbs ∣ (r ^ 2 * (2 * a + b_s + c_s)).natAbs := Int.natAbs_dvd_natAbs.mpr hZ
      simpa [w, r, Int.natAbs_mul, Int.natAbs_pow] using hN
    exact hcop_sq.dvd_of_dvd_mul_left hprod_dvd
  have hw2_le_den : w ^ 2 ≤ 2 * a + b_s + c_s := by
    have hpos_nat : 0 < (2 * a + b_s + c_s).natAbs := Int.natAbs_pos.mpr (ne_of_gt hden_red_pos)
    have hle_nat : p.w ^ 2 ≤ (2 * a + b_s + c_s).natAbs := Nat.le_of_dvd hpos_nat hw2_dvd_den
    have hle_Z : ((p.w ^ 2 : ℕ) : ℤ) ≤ ((2 * a + b_s + c_s).natAbs : ℤ) := by exact_mod_cast hle_nat
    have habs_eq : ((2 * a + b_s + c_s).natAbs : ℤ) = 2 * a + b_s + c_s :=
      Int.natAbs_of_nonneg (le_of_lt hden_red_pos)
    rw [habs_eq] at hle_Z
    simpa [w] using hle_Z
  -- Cota 2a + b_s + c_s < 6a => w² < 6a => a > 4^N > N
  have hbs_lt : b_s < 2 * a := by nlinarith only [h2a2, ha_pos, sq_nonneg c_s]
  have hcs_lt : c_s < 2 * a := by nlinarith only [h2a2, ha_pos, sq_nonneg b_s]
  have h6a : w ^ 2 < 6 * a := by linarith only [hw2_le_den, hbs_lt, hcs_lt]
  have hw2_ge : 9 * (4 : ℤ) ^ N ≤ w ^ 2 := by
    have hw_geZ : 3 * (2 : ℤ) ^ N ≤ w := by dsimp [w]; exact_mod_cast hw_ge
    have h2nn : (0 : ℤ) ≤ (2 : ℤ) ^ N := pow_nonneg (by norm_num) N
    have hsq : (3 * (2 : ℤ) ^ N) ^ 2 ≤ w ^ 2 := by nlinarith only [hw_geZ, h2nn]
    have h4 : (3 * (2 : ℤ) ^ N) ^ 2 = 9 * (4 : ℤ) ^ N := by
      rw [mul_pow, ← pow_mul, mul_comm N 2, pow_mul]; norm_num
    linarith only [hsq, h4]
  have ha_gt_4N : (4 : ℤ) ^ N < a := by
    have h4pos : (1 : ℤ) ≤ (4 : ℤ) ^ N := one_le_pow₀ (by norm_num)
    linarith only [h6a, hw2_ge, h4pos]
  have ha_gt_N : (N : ℤ) < a := by
    have hN4 : (N : ℤ) < (4 : ℤ) ^ N := by exact_mod_cast pow4_gt_nat N
    linarith only [ha_gt_4N, hN4]
  have ha_ge2 : 2 ≤ a := by
    have h4pos : (1 : ℤ) ≤ (4 : ℤ) ^ N := one_le_pow₀ (by norm_num)
    linarith only [ha_gt_4N, h4pos]
  -- Tomar valores absolutos positivos (a, |b_s|, |c_s|, |d_s|)
  set b : ℤ := |b_s|
  set c : ℤ := |c_s|
  set d : ℤ := |d_s|
  have hcop_ab_pos : Nat.Coprime a.natAbs b.natAbs := by
    simpa [b, Int.natAbs_abs] using hcop_ab
  have hb_pos : 0 < b := by
    have hb_ne : b ≠ 0 := by
      intro hb0
      have hbn0 : b.natAbs = 0 := by rw [hb0]; rfl
      rw [hbn0] at hcop_ab_pos
      have ha1 : a.natAbs = 1 := by simpa [Nat.Coprime] using hcop_ab_pos
      omega
    exact lt_of_le_of_ne (abs_nonneg b_s) (Ne.symm hb_ne)
  have hab_ne : a ≠ b := by
    intro hab_eq
    have hnat : a.natAbs = b.natAbs := congrArg Int.natAbs hab_eq
    rw [← hnat] at hcop_ab_pos
    have ha1 : a.natAbs = 1 := by simpa [Nat.Coprime] using hcop_ab_pos
    omega
  have hc_pos_eq : 2 * a ^ 2 - b ^ 2 = c ^ 2 := by
    simpa [b, c, sq_abs] using h2a2
  have hd_pos_eq : a ^ 2 + 8 * b ^ 2 = d ^ 2 := by
    simpa [b, d, sq_abs] using ha28
  have hMaster := familia_parametrica_7de9_T4_magica_distinta_primitiva_8_150
    ha_pos hb_pos hab_ne hcop_ab_pos hc_pos_eq hd_pos_eq
  rcases hMaster with ⟨hMag, hSiete, hNoNulas, hDist, hPrim, _, _⟩
  have hE_gt : 4 * (N : ℤ) ^ 2 < (matrizT4 a b).c11 := by
    dsimp [matrizT4]
    have hNnn : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
    have hN2_lt : (N : ℤ) ^ 2 < a ^ 2 := by nlinarith only [ha_gt_N, hNnn]
    have hb2_ge1 : 1 ≤ b ^ 2 := by nlinarith only [hb_pos]
    nlinarith only [hN2_lt, hb2_ge1, ha_pos]
  exact ⟨a, b, c, d, ha_gt_N, hb_pos, hab_ne, hcop_ab_pos, hc_pos_eq, hd_pos_eq,
         hE_gt, hMag, hSiete, hNoNulas, hDist, hPrim⟩

#print axioms infinitud_familia_7de9_T4_primitiva_8_150

end MILO_Seccion_8_150
