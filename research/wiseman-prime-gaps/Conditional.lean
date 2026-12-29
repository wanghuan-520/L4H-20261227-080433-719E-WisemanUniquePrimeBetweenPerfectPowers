import Mathlib
import Target

open UniqueFactorizationMonoid

namespace Wiseman

/-- An integer-power form of the ABC estimate at exponent 42/41. -/
def AbcBound (K : ℕ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (a + b) ^ 41 ≤ K * radical (a * b * (a + b)) ^ 42

/-- The distance to the second prime above x is O(x^(1/8)). -/
def TwoPrimeBound (D N : ℕ) : Prop :=
  ∀ x ≥ N, ∃ p q : ℕ, x < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ (q - x) ^ 8 ≤ D * x

private theorem radPow {x a k j : ℕ} (ha : 0 < a) (hk : 0 < k) (hj : j ≤ k)
    (hx : x = a ^ k) : radical x ^ j ≤ x := by
  have hrad : radical a ≤ a := Nat.le_of_dvd ha radical_dvd_self
  rw [hx, radical_pow a hk.ne']
  exact (Nat.pow_le_pow_left hrad j).trans (Nat.pow_le_pow_right ha hj)

private theorem radMixed {x y : ℕ} (hxy : x ≤ y)
    (hx : radical x ^ 2 ≤ x) (hy : radical y ^ 3 ≤ y) :
    (radical x * radical y) ^ 6 ≤ y ^ 5 := by
  calc
    (radical x * radical y) ^ 6 = (radical x ^ 2) ^ 3 * (radical y ^ 3) ^ 2 := by ring
    _ ≤ y ^ 3 * y ^ 2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (hx.trans hxy) 3) (Nat.pow_le_pow_left hy 2)
    _ = y ^ 5 := by ring

private theorem radMixedRev {x y : ℕ} (hxy : x ≤ y)
    (hx : radical x ^ 3 ≤ x) (hy : radical y ^ 2 ≤ y) :
    (radical x * radical y) ^ 6 ≤ y ^ 5 := by
  calc
    (radical x * radical y) ^ 6 = (radical x ^ 3) ^ 2 * (radical y ^ 2) ^ 3 := by ring
    _ ≤ y ^ 2 * y ^ 3 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (hx.trans hxy) 2) (Nat.pow_le_pow_left hy 3)
    _ = y ^ 5 := by ring

private theorem squareGap {a b : ℕ} (h : a ^ 2 < b ^ 2) : b ^ 2 ≤ (b ^ 2 - a ^ 2) ^ 2 := by
  have hab : a < b := by
    by_contra! hba
    exact (not_lt_of_ge (Nat.pow_le_pow_left hba 2)) h
  have hb : b ≤ b ^ 2 - a ^ 2 := by
    have hs : b ^ 2 = a ^ 2 + (b - a) * (b + a) := by
      have e : b = a + (b - a) := by omega
      calc
        b ^ 2 = (a + (b - a)) ^ 2 := congrArg (· ^ 2) e
        _ = a ^ 2 + (b - a) * ((a + (b - a)) + a) := by ring
        _ = a ^ 2 + (b - a) * (b + a) := by rw [← e]
    have hmul : b ≤ (b - a) * (b + a) := calc
      b = 1 * b := by simp
      _ ≤ (b - a) * (b + a) := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact Nat.pow_le_pow_left hb 2

private theorem abcMixedGap {K x y : ℕ} (hK : 0 < K) (hAbc : AbcBound K)
    (hx : 0 < x) (hxy : x < y) (hRad : (radical x * radical y) ^ 6 ≤ y ^ 5) :
    y ≤ K ^ 6 * (y - x) ^ 7 := by
  let g := y - x
  let d := x.gcd g
  let a := x / d
  let b := g / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hx
  have hax : a * d = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x g)
  have hbg : b * d = g := Nat.div_mul_cancel (Nat.gcd_dvd_right x g)
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at hax; omega)
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hbg; omega)
  have hc : (a + b) * d = y := by rw [Nat.add_mul, hax, hbg]; dsimp [g]; omega
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hd
  let R := radical (a * b * (a + b))
  have hA : (a + b) ^ 41 ≤ K * R ^ 42 := hAbc a b ha hb hcop
  have hypos : 0 < y := hx.trans hxy
  have hRadX : radical a ≤ radical x :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero radical_ne_zero)
      (radical_dvd_radical ⟨d, hax.symm⟩ hx.ne')
  have hRadY : radical (a + b) ≤ radical y :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero radical_ne_zero)
      (radical_dvd_radical ⟨d, hc.symm⟩ hypos.ne')
  have hRdiv : R ∣ radical a * radical b * radical (a + b) :=
    radical_mul_dvd.trans (mul_dvd_mul_right radical_mul_dvd _)
  have hRadPos (n : ℕ) : 0 < radical n := Nat.pos_of_ne_zero radical_ne_zero
  have hRle : R ≤ (radical x * radical y) * b := by
    have hprod := Nat.mul_pos (Nat.mul_pos (hRadPos a) (hRadPos b)) (hRadPos (a + b))
    apply (Nat.le_of_dvd hprod hRdiv).trans
    have h := Nat.mul_le_mul (Nat.mul_le_mul hRadX (Nat.le_of_dvd hb radical_dvd_self)) hRadY
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  have hR6 : R ^ 6 ≤ y ^ 5 * b ^ 6 := by
    exact (Nat.pow_le_pow_left hRle 6).trans (by rw [mul_pow]; exact Nat.mul_le_mul_right _ hRad)
  have h246 : y ^ 246 ≤ K ^ 6 * (y ^ 210 * g ^ 252) := by
    calc
      y ^ 246 = ((a + b) ^ 41) ^ 6 * d ^ 246 := by rw [← hc, mul_pow, ← pow_mul]
      _ ≤ (K * R ^ 42) ^ 6 * d ^ 252 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hA 6) (Nat.pow_le_pow_right hd (by omega))
      _ = K ^ 6 * ((R ^ 6) ^ 42 * d ^ 252) := by ring
      _ ≤ K ^ 6 * ((y ^ 5 * b ^ 6) ^ 42 * d ^ 252) := by gcongr
      _ = K ^ 6 * (y ^ 210 * (b * d) ^ 252) := by ring
      _ = K ^ 6 * (y ^ 210 * g ^ 252) := by rw [hbg]
  have h36 : y ^ 36 ≤ K ^ 6 * g ^ 252 := by
    apply Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < y ^ 210)
    calc
      y ^ 210 * y ^ 36 = y ^ 246 := by ring
      _ ≤ K ^ 6 * (y ^ 210 * g ^ 252) := h246
      _ = y ^ 210 * (K ^ 6 * g ^ 252) := by ring
  have hh : K ^ 6 ≤ (K ^ 6) ^ 36 := calc
    _ = (K ^ 6) ^ 1 := by rw [pow_one]
    _ ≤ (K ^ 6) ^ 36 := Nat.pow_le_pow_right (by positivity) (by omega)
  have hfinal : y ^ 36 ≤ (K ^ 6 * g ^ 7) ^ 36 := by
    calc
      _ ≤ K ^ 6 * g ^ 252 := h36
      _ ≤ (K ^ 6) ^ 36 * g ^ 252 := Nat.mul_le_mul_right _ hh
      _ = (K ^ 6 * g ^ 7) ^ 36 := by ring
  by_contra! hy
  exact (not_lt_of_ge hfinal) (Nat.pow_lt_pow_left hy (by decide))

theorem abcPowerGap {K x y : ℕ} (hK : 0 < K) (hAbc : AbcBound K)
    (hxy : x < y) (hx : wisemanPower x) (hy : wisemanPower y) :
    y ≤ K ^ 6 * (y - x) ^ 7 := by
  obtain ⟨a, k, ha, hk, rfl⟩ := hx
  obtain ⟨b, l, hb, hl, rfl⟩ := hy
  have hxpos : 0 < a ^ k := by positivity
  by_cases hk' : k = 2
  · by_cases hl' : l = 2
    · subst k l
      exact (squareGap hxy).trans (by
        calc
          _ ≤ (b ^ 2 - a ^ 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
          _ ≤ K ^ 6 * (b ^ 2 - a ^ 2) ^ 7 := by
            simpa using Nat.mul_le_mul_right ((b ^ 2 - a ^ 2) ^ 7)
              (show 1 ≤ K ^ 6 from Nat.pow_pos hK))
    · exact abcMixedGap hK hAbc hxpos hxy <|
        radMixed hxy.le (radPow ha (by omega) hk rfl) (radPow hb (by omega) (by omega) rfl)
  · exact abcMixedGap hK hAbc hxpos hxy <|
      radMixedRev hxy.le (radPow ha (by omega) (by omega) rfl) (radPow hb (by omega) hl rfl)

theorem conditionalRefutation {K D N : ℕ} (hK : 0 < K) (hAbc : AbcBound K)
    (hPrime : TwoPrimeBound D N) : ¬ wishpool_target_prop := by
  intro target
  let L := K ^ 6
  let B := max N (L * (D * L) ^ 7)
  obtain ⟨x, y, hxB, hxy, hx, hy, _, ⟨r, _, hu⟩⟩ := target B
  have hxN : N ≤ x := (le_max_left _ _).trans hxB.le
  obtain ⟨p, q, hxp, hpq, hp, hq, hqBound⟩ := hPrime x hxN
  have hyq : y ≤ q := by
    by_contra! hqy
    have hpr := hu p ⟨hxp, hpq.trans hqy, hp⟩
    have hqr := hu q ⟨hxp.trans hpq, hqy, hq⟩
    exact hpq.ne (hpr.trans hqr.symm)
  let g := y - x
  have hg : 0 < g := by dsimp [g]; omega
  have gap : y ≤ L * g ^ 7 := abcPowerGap hK hAbc hxy hx hy
  have g8 : g ^ 8 ≤ (D * L) * g ^ 7 := by
    calc
      _ ≤ (q - x) ^ 8 := Nat.pow_le_pow_left (Nat.sub_le_sub_right hyq x) 8
      _ ≤ D * x := hqBound
      _ ≤ D * y := Nat.mul_le_mul_left D hxy.le
      _ ≤ D * (L * g ^ 7) := Nat.mul_le_mul_left D gap
      _ = (D * L) * g ^ 7 := by ring
  have gBound : g ≤ D * L := by
    apply Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < g ^ 7)
    rw [← pow_succ']
    exact g8
  have hBound : y ≤ L * (D * L) ^ 7 :=
    gap.trans (Nat.mul_le_mul_left L (Nat.pow_le_pow_left gBound 7))
  exact (not_lt_of_ge ((hxy.le.trans hBound).trans (le_max_right _ _))) hxB

end Wiseman
