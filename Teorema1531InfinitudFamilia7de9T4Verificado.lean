import Teorema1531InfinitudFamilia7de9T4
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Logro Matemático #13 — Teorema #1531 de MILO (`infinitud_familia_7de9_T4_primitiva_8_150`) — Módulo Verificado

Contiene el Teorema #1531 puro junto con cuatro motores estructurales y el Teorema Maestro
para la infinitud de la familia primitiva `F_{MILO-7/9}` (geometría `T4`, con signo `±z²`):

1. Motor 1 (`cota_centro_arbitrario_y_unicidad_1531`): para cualquier umbral entero `B : ℤ`,
   existe una matriz `matrizT4 a b` primitiva `7/9` con centro estrictamente superior a `B`
   (`B < M.c11`).
2. Motor 2 (`infinitud_estricta_orbitas_primitivas_1531`): para cualquier lista finita de
   centros `L : List ℤ`, existe una matriz primitiva `7/9` en geometría `T4` cuyo centro
   es estrictamente mayor que todos los elementos de `L` (por tanto fuera de `L`, probando
   que existen infinitas órbitas diédricas/de escala primitivas dos a dos distintas).
3. Motor 3 (`puente_polinomico_grado6_y_testigos_N0_N1_1531`): identidades simbólicas exactas
   del puente polinómico de grado 6 desde `E_{MILO}` a la cuártica bicuadrática `(2A²-B²=C²,
   A²+8B²=D²)` junto con los testigos coprimos exactos de `N = 0` (`(97, 7, 137, 99)`,
   `E = 1358² = 1.844.164`) y `N = 1` (`a = 760738753716514369`, `b = 173121676887959471`).
4. Motor 4 (`cota_lineal_denominador_y_necesidad_coprimalidad_1531`): cota estructural
   `2a + b_s + c_s < 6a` que fuerza `w² < 6a ⇒ a > 4^N`, y necesidad de `a ≥ 2` junto con
   `gcd(a, |b_s|) = 1` para garantizar `|b_s| > 0` y `a ≠ |b_s|`.
-/

namespace MILO_Seccion_8_150

/-- Motor 1: Para todo umbral entero `B : ℤ`, existe un cuadrado mágico 3×3 primitivo
    `7/9` con signo en geometría `T4` cuyo centro supera estrictamente a `B`. -/
theorem cota_centro_arbitrario_y_unicidad_1531 (B : ℤ) :
    ∃ a b c d : ℤ,
      0 < a ∧ 0 < b ∧ a ≠ b ∧
      Nat.Coprime a.natAbs b.natAbs ∧
      2 * a ^ 2 - b ^ 2 = c ^ 2 ∧
      a ^ 2 + 8 * b ^ 2 = d ^ 2 ∧
      let M := matrizT4 a b
      B < M.c11 ∧
      EsMagica M ∧ TieneSieteCuadradosT4 M ∧ NueveNoNulas M ∧ NueveDistintas M ∧ EsPrimitiva M := by
  let N : ℕ := B.natAbs + 1
  obtain ⟨a, b, c, d, haN, hb, hab, hcop, hc, hd, hE, hMag, hSiete, hNoNulas, hDist, hPrim⟩ :=
    infinitud_familia_7de9_T4_primitiva_8_150 N
  have ha_pos : 0 < a := by omega
  have hB_le : B ≤ (N : ℤ) := by
    dsimp [N]
    have hle : B ≤ (B.natAbs : ℤ) := Int.le_natAbs
    omega
  have hN_le_4N2 : (N : ℤ) ≤ 4 * (N : ℤ) ^ 2 := by
    have hN1 : (1 : ℤ) ≤ (N : ℤ) := by dsimp [N]; omega
    nlinarith only [hN1]
  have hB_lt : B < (matrizT4 a b).c11 := by linarith only [hB_le, hN_le_4N2, hE]
  exact ⟨a, b, c, d, ha_pos, hb, hab, hcop, hc, hd, hB_lt, hMag, hSiete, hNoNulas, hDist, hPrim⟩

private lemma exists_upper_bound_list (L : List ℤ) : ∃ B : ℤ, ∀ x ∈ L, x ≤ B := by
  induction L with
  | nil => exact ⟨0, by intro x hx; cases hx⟩
  | cons y ys ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max y B, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (hB x hmem) (le_max_right _ _)

/-- Motor 2: Infinitud estricta de órbitas primitivas — ninguna lista finita de centros
    `L : List ℤ` agota la familia `F_{MILO-7/9}` (siempre existe una nueva matriz primitiva
    `7/9` en geometría `T4` cuyo centro no pertenece a `L`). -/
theorem infinitud_estricta_orbitas_primitivas_1531 (L : List ℤ) :
    ∃ a b c d : ℤ,
      0 < a ∧ 0 < b ∧ a ≠ b ∧
      Nat.Coprime a.natAbs b.natAbs ∧
      2 * a ^ 2 - b ^ 2 = c ^ 2 ∧
      a ^ 2 + 8 * b ^ 2 = d ^ 2 ∧
      let M := matrizT4 a b
      (∀ x ∈ L, x < M.c11) ∧ M.c11 ∉ L ∧
      EsMagica M ∧ TieneSieteCuadradosT4 M ∧ NueveNoNulas M ∧ NueveDistintas M ∧ EsPrimitiva M := by
  obtain ⟨B, hB⟩ := exists_upper_bound_list L
  obtain ⟨a, b, c, d, ha, hb, hab, hcop, hc, hd, hlt, hMag, hSiete, hNoNulas, hDist, hPrim⟩ :=
    cota_centro_arbitrario_y_unicidad_1531 B
  have hall : ∀ x ∈ L, x < (matrizT4 a b).c11 := fun x hx => lt_of_le_of_lt (hB x hx) hlt
  have hnotmem : (matrizT4 a b).c11 ∉ L := fun hmem => lt_irrefl _ (hall _ hmem)
  exact ⟨a, b, c, d, ha, hb, hab, hcop, hc, hd, hall, hnotmem, hMag, hSiete, hNoNulas, hDist, hPrim⟩

/-- Motor 3: Identidades simbólicas exactas del puente polinómico de grado 6 y testigos
    reducidos exactos correspondientes a `N = 0` (`(97, 7, 137, 99)`) y `N = 1`
    (`(760738753716514369, 173121676887959471, 1061826627940650191, 904705682238233667)`). -/
theorem puente_polinomico_grado6_y_testigos_N0_N1_1531 :
    (∀ r s z w : ℤ,
      s ^ 2 = z ^ 2 + w ^ 2 → r ^ 2 = z ^ 2 + 17 * w ^ 2 →
      let A : ℤ := 48 * r * s * w ^ 3 * z + 153 * w ^ 6 + 307 * w ^ 4 * z ^ 2 + 27 * w ^ 2 * z ^ 4 + z ^ 6
      let B : ℤ := -6 * r * s * w ^ 3 * z - 6 * r * s * w * z ^ 3 + 153 * w ^ 6 + w ^ 4 * z ^ 2 - 25 * w ^ 2 * z ^ 4 - z ^ 6
      let C : ℤ := 102 * r * s * w ^ 3 * z + 6 * r * s * w * z ^ 3 + 153 * w ^ 6 + 289 * w ^ 4 * z ^ 2 + 7 * w ^ 2 * z ^ 4 - z ^ 6
      let D : ℤ := 16 * r * s * w * z ^ 3 + 459 * w ^ 6 + 153 * w ^ 4 * z ^ 2 + 81 * w ^ 2 * z ^ 4 + 3 * z ^ 6
      2 * A ^ 2 - B ^ 2 = C ^ 2 ∧
      A ^ 2 + 8 * B ^ 2 = D ^ 2 ∧
      2 * A + B + C = 4 * w ^ 2 * (48 * r * s * w * z + 153 * w ^ 4 + 226 * w ^ 2 * z ^ 2 + 9 * z ^ 4) ∧
      r ^ 2 * (2 * A + B + C) = w ^ 2 * (2 * (17 * A + 8 * C + 3 * D))) ∧
    (2 * (97 : ℤ) ^ 2 - 7 ^ 2 = 137 ^ 2 ∧
     (97 : ℤ) ^ 2 + 8 * 7 ^ 2 = 99 ^ 2 ∧
     (matrizT4 97 7).c11 = 1358 ^ 2) ∧
    (2 * (760738753716514369 : ℤ) ^ 2 - 173121676887959471 ^ 2 = 1061826627940650191 ^ 2 ∧
     (760738753716514369 : ℤ) ^ 2 + 8 * 173121676887959471 ^ 2 = 904705682238233667 ^ 2) := by
  refine ⟨?_, by norm_num [matrizT4], by norm_num⟩
  intro r s z w hs2 hr2
  have hrs_sq : (r * s) ^ 2 = (z ^ 2 + 17 * w ^ 2) * (z ^ 2 + w ^ 2) := by
    calc (r * s) ^ 2 = r ^ 2 * s ^ 2 := by ring
      _ = (z ^ 2 + 17 * w ^ 2) * (z ^ 2 + w ^ 2) := by rw [hr2, hs2]
  dsimp only
  refine ⟨?_, ?_, by ring, ?_⟩
  · linear_combination -72 * w ^ 2 * z ^ 2 * (9 * w ^ 2 + z ^ 2) ^ 2 * hrs_sq
  · linear_combination 32 * w ^ 2 * z ^ 2 * (9 * w ^ 2 + z ^ 2) ^ 2 * hrs_sq
  · rw [hr2]; ring

/-- Motor 4: Cota lineal del denominador `2a + b_s + c_s < 6a` (que fuerza `w² < 6a`) y
    necesidad estructural de `a ≥ 2` junto con coprimalidad `gcd(a, |b_s|) = 1` para
    asegurar `|b_s| > 0` y `a ≠ |b_s|` (y contraejemplo con `a = 1`: `(1, 1, 1, 3)` colapsa). -/
theorem cota_lineal_denominador_y_necesidad_coprimalidad_1531 :
    (∀ a b_s c_s : ℤ, 0 < a → 2 * a ^ 2 - b_s ^ 2 = c_s ^ 2 →
      b_s < 2 * a ∧ c_s < 2 * a ∧ 2 * a + b_s + c_s < 6 * a) ∧
    (∀ a b_s : ℤ, 2 ≤ a → Nat.Coprime a.natAbs b_s.natAbs →
      0 < |b_s| ∧ a ≠ |b_s|) ∧
    (2 * (1 : ℤ) ^ 2 - 1 ^ 2 = 1 ^ 2 ∧ (1 : ℤ) ^ 2 + 8 * 1 ^ 2 = 3 ^ 2 ∧
     (matrizT4 1 1).c00 = (matrizT4 1 1).c11) := by
  refine ⟨?_, ?_, by norm_num [matrizT4]⟩
  · intro a b_s c_s ha h2
    have hb : b_s < 2 * a := by nlinarith only [h2, ha, sq_nonneg c_s]
    have hc : c_s < 2 * a := by nlinarith only [h2, ha, sq_nonneg b_s]
    exact ⟨hb, hc, by linarith only [hb, hc]⟩
  · intro a b_s ha2 hcop
    have hcop_abs : Nat.Coprime a.natAbs (|b_s|).natAbs := by
      simpa [Int.natAbs_abs] using hcop
    constructor
    · have hb_ne : |b_s| ≠ 0 := by
        intro h0
        have hn0 : (|b_s|).natAbs = 0 := by rw [h0]; rfl
        rw [hn0] at hcop_abs
        have ha1 : a.natAbs = 1 := by simpa [Nat.Coprime] using hcop_abs
        omega
      exact lt_of_le_of_ne (abs_nonneg b_s) (Ne.symm hb_ne)
    · intro hab
      have hnat : a.natAbs = (|b_s|).natAbs := congrArg Int.natAbs hab
      rw [← hnat] at hcop_abs
      have ha1 : a.natAbs = 1 := by simpa [Nat.Coprime] using hcop_abs
      omega

/-- Teorema Maestro del Logro #13 (Teorema #1531): unifica el teorema de infinitud
    constructiva `infinitud_familia_7de9_T4_primitiva_8_150`, la infinitud estricta de
    órbitas primitivas fuera de cualquier lista finita de centros, y los testigos exactos
    de los dos primeros niveles `N = 0, 1`. -/
theorem teorema_1531_maestro_infinitud_7de9_T4 :
    (∀ N : ℕ, ∃ a b c d : ℤ,
      (N : ℤ) < a ∧ 0 < b ∧ a ≠ b ∧ Nat.Coprime a.natAbs b.natAbs ∧
      2 * a ^ 2 - b ^ 2 = c ^ 2 ∧ a ^ 2 + 8 * b ^ 2 = d ^ 2 ∧
      4 * (N : ℤ) ^ 2 < (matrizT4 a b).c11 ∧
      EsMagica (matrizT4 a b) ∧ TieneSieteCuadradosT4 (matrizT4 a b) ∧
      NueveNoNulas (matrizT4 a b) ∧ NueveDistintas (matrizT4 a b) ∧
      EsPrimitiva (matrizT4 a b)) ∧
    (∀ L : List ℤ, ∃ a b : ℤ,
      (matrizT4 a b).c11 ∉ L ∧
      EsMagica (matrizT4 a b) ∧ TieneSieteCuadradosT4 (matrizT4 a b) ∧
      NueveNoNulas (matrizT4 a b) ∧ NueveDistintas (matrizT4 a b) ∧
      EsPrimitiva (matrizT4 a b)) ∧
    ((matrizT4 97 7).c11 = 1358 ^ 2 ∧
     2 * (760738753716514369 : ℤ) ^ 2 - 173121676887959471 ^ 2 = 1061826627940650191 ^ 2) := by
  refine ⟨infinitud_familia_7de9_T4_primitiva_8_150, ?_, ?_⟩
  · intro L
    obtain ⟨a, b, _, _, _, _, _, _, _, _, _, hnotmem, hMag, hSiete, hNoNulas, hDist, hPrim⟩ :=
      infinitud_estricta_orbitas_primitivas_1531 L
    exact ⟨a, b, hnotmem, hMag, hSiete, hNoNulas, hDist, hPrim⟩
  · exact ⟨puente_polinomico_grado6_y_testigos_N0_N1_1531.2.1.2.2,
           puente_polinomico_grado6_y_testigos_N0_N1_1531.2.2.1⟩

#print axioms infinitud_familia_7de9_T4_primitiva_8_150
#print axioms cota_centro_arbitrario_y_unicidad_1531
#print axioms infinitud_estricta_orbitas_primitivas_1531
#print axioms puente_polinomico_grado6_y_testigos_N0_N1_1531
#print axioms cota_lineal_denominador_y_necesidad_coprimalidad_1531
#print axioms teorema_1531_maestro_infinitud_7de9_T4

end MILO_Seccion_8_150
