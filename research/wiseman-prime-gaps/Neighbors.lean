import Mathlib
import Target

def Wiseman.PrimeGap (a b : ℕ) : Prop :=
  a < b ∧ a.Prime ∧ b.Prime ∧ ∀ n, a < n → n < b → ¬n.Prime

theorem Wiseman.power_not_prime {x : ℕ} (hx : wisemanPower x) : ¬x.Prime := by
  obtain ⟨a,k,_,hk,rfl⟩ := hx
  exact Nat.Prime.not_prime_pow hk

theorem Wiseman.prime_between_iff {x y q p r : ℕ}
    (hx : wisemanPower x) (hy : wisemanPower y)
    (hqp : Wiseman.PrimeGap q p) (hpr : Wiseman.PrimeGap p r)
    (hxp : x < p) (hpy : p < y) :
    (∃! t : ℕ, x < t ∧ t < y ∧ t.Prime) ↔ q < x ∧ y < r := by
  constructor
  · rintro ⟨t, _, ht⟩
    have hp_eq := ht p ⟨hxp,hpy,hqp.2.2.1⟩
    constructor
    · by_contra! h
      rcases h.eq_or_lt with he | he
      · exact (Wiseman.power_not_prime hx) (he ▸ hqp.2.1)
      · have hq_eq := ht q ⟨he,hqp.1.trans hpy,hqp.2.1⟩
        exact hqp.1.ne (hq_eq.trans hp_eq.symm)
    · by_contra! h
      rcases h.eq_or_lt with he | he
      · exact (Wiseman.power_not_prime hy) (he ▸ hpr.2.2.1)
      · have hr_eq := ht r ⟨hxp.trans hpr.1,he,hpr.2.2.1⟩
        exact hpr.1.ne (hp_eq.trans hr_eq.symm)
  · rintro ⟨hqx,hyr⟩
    refine ⟨p,⟨hxp,hpy,hqp.2.2.1⟩,?_⟩
    rintro t ⟨hxt,hty,ht⟩
    rcases lt_trichotomy t p with h | h | h
    · exact False.elim (hqp.2.2.2 t (hqx.trans hxt) h ht)
    · exact h
    · exact False.elim (hpr.2.2.2 t h (hty.trans hyr) ht)

theorem Wiseman.width_with_endpoint_slack {x y q p r : ℕ}
    (hx : wisemanPower x) (hy : wisemanPower y)
    (hqp : Wiseman.PrimeGap q p) (hpr : Wiseman.PrimeGap p r)
    (hxp : x < p) (hpy : p < y)
    (hu : ∃! t : ℕ, x < t ∧ t < y ∧ t.Prime) :
    y - x + 2 ≤ r - q := by
  obtain ⟨hl,hr⟩ := (Wiseman.prime_between_iff hx hy hqp hpr hxp hpy).mp hu
  omega

theorem Wiseman.left_prime_gap {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∃ q, Wiseman.PrimeGap q p := by
  classical
  let s := (Finset.range p).filter Nat.Prime
  have hs : s.Nonempty := ⟨2,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp2,Nat.prime_two⟩⟩
  let q := s.max' hs
  obtain ⟨hqp,hq⟩ : q < p ∧ q.Prime := by
    exact (Finset.mem_filter.mp (Finset.max'_mem s hs)).imp Finset.mem_range.mp id
  refine ⟨q,hqp,hq,hp,?_⟩
  intro n hqn hnp hn
  exact hqn.not_ge (Finset.le_max' s n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnp,hn⟩))

theorem Wiseman.right_prime_gap {p : ℕ} (hp : p.Prime) :
    ∃ r, Wiseman.PrimeGap p r := by
  have h : ∃ r, p < r ∧ r.Prime := Nat.exists_infinite_primes (p+1)
  classical
  obtain ⟨hpr,hr⟩ := Nat.find_spec h
  refine ⟨Nat.find h,hpr,hp,hr,?_⟩
  intro n hpn hnr hn
  exact hnr.not_ge (Nat.find_min' h ⟨hpn,hn⟩)

theorem Wiseman.qualifying_iff_bracketed {x y : ℕ}
    (hx : wisemanPower x) (hy : wisemanPower y) :
    (∃! p : ℕ, x < p ∧ p < y ∧ p.Prime) ↔
      ∃ q p r : ℕ, x < p ∧ p < y ∧ Wiseman.PrimeGap q p ∧
        Wiseman.PrimeGap p r ∧ q < x ∧ y < r := by
  constructor
  · intro hu
    obtain ⟨p, ⟨hxp,hpy,hp⟩, hu'⟩ := hu
    have hp2 : 2 < p := by
      by_contra! h
      have h2 : p = 2 := le_antisymm h hp.two_le
      subst p
      have h3 : 3 < y := by
        by_contra! hn
        have : y = 3 := by omega
        exact Wiseman.power_not_prime hy (this ▸ Nat.prime_three)
      have h := hu' 3 ⟨by omega,h3,Nat.prime_three⟩
      omega
    obtain ⟨q,hq⟩ := Wiseman.left_prime_gap hp hp2
    obtain ⟨r,hr⟩ := Wiseman.right_prime_gap hp
    have hu'' : ∃! t : ℕ, x < t ∧ t < y ∧ t.Prime :=
      ⟨p,⟨hxp,hpy,hp⟩,hu'⟩
    exact ⟨q,p,r,hxp,hpy,hq,hr,(Wiseman.prime_between_iff hx hy hq hr hxp hpy).mp hu''⟩
  · rintro ⟨q,p,r,hxp,hpy,hq,hr,hqx,hyr⟩
    exact (Wiseman.prime_between_iff hx hy hq hr hxp hpy).mpr ⟨hqx,hyr⟩

theorem Wiseman.frozen_iff_bracketed :
    wishpool_target_prop ↔
      ∀ B : ℕ, ∃ q x p y r : ℕ, B < x ∧ q < x ∧ x < p ∧ p < y ∧ y < r ∧
        Wiseman.PrimeGap q p ∧ Wiseman.PrimeGap p r ∧
        wisemanPower x ∧ wisemanPower y ∧
        (∀ z : ℕ, x < z → z < y → ¬wisemanPower z) := by
  constructor
  · intro h B
    obtain ⟨x,y,hBx,_,hx,hy,hxy,hu⟩ := h B
    obtain ⟨q,p,r,hxp,hpy,hqp,hpr,hqx,hyr⟩ := (Wiseman.qualifying_iff_bracketed hx hy).mp hu
    exact ⟨q,x,p,y,r,hBx,hqx,hxp,hpy,hyr,hqp,hpr,hx,hy,hxy⟩
  · intro h B
    obtain ⟨q,x,p,y,r,hBx,hqx,hxp,hpy,hyr,hqp,hpr,hx,hy,hxy⟩ := h B
    exact ⟨x,y,hBx,hxp.trans hpy,hx,hy,hxy,
      (Wiseman.qualifying_iff_bracketed hx hy).mpr ⟨q,p,r,hxp,hpy,hqp,hpr,hqx,hyr⟩⟩
