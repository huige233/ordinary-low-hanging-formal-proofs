import Caterpillar

open scoped BigOperators Polynomial
open Finset Polynomial

namespace FourSpine

def thick (bound : ℕ) (leaves : Spine) : Prop :=
  bound ≤ leaves.1 ∧ bound ≤ leaves.2.1 ∧ bound ≤ leaves.2.2.1 ∧ bound ≤ leaves.2.2.2

def restricted : Finset Spine := spines.filter positive

noncomputable def remFactor (c : ℕ) : Poly := if c = 0 then 1 + X + X ^ 2 else leafFactor c

def cost (c n : ℕ) : ℕ := if c = 0 then n else 0

theorem split_factor (c n : ℕ) :
    leafFactor c ^ n = X ^ cost c n * remFactor c ^ n := by
  by_cases h : c = 0
  · simp [h, cost, remFactor, leafFactor_zero, mul_pow]
  · simp [h, cost, remFactor]

def minWeight (l c : Spine) : ℕ := weight c + cost c.1 l.1 + cost c.2.1 l.2.1 +
  cost c.2.2.1 l.2.2.1 + cost c.2.2.2 l.2.2.2

theorem minWeight_dvd (l c : Spine) : (X : Poly) ^ minWeight l c ∣ term l c := by
  use remFactor c.1 ^ l.1 * remFactor c.2.1 ^ l.2.1 *
    remFactor c.2.2.1 ^ l.2.2.1 * remFactor c.2.2.2 ^ l.2.2.2
  simp only [term, monomialSum, minWeight, pow_add, split_factor]
  ring

theorem high_of_zero {l c : Spine} {b k : ℕ} (hb : thick b l) (hbmin : 4 ≤ b)
    (hk : k ≤ b + 3) (hc : c ∈ spines) (h : ¬positive c) : k < minWeight l c := by
  rcases hb with ⟨ha, hb, hd, he⟩
  obtain ⟨_, hn, ho, hp⟩ := spines_iff.mp hc
  dsimp [positive] at h
  dsimp [minWeight, weight, cost]
  split_ifs <;> omega

theorem coeff_restricted {l : Spine} {b k : ℕ} (hb : thick b l) (hbmin : 4 ≤ b)
    (hk : k ≤ b + 3) :
    (ordinary l).coeff k = ∑ c ∈ restricted, (term l c).coeff k := by
  rw [transfer, finset_sum_coeff]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro c hc he
  have h : ¬ positive c := fun p => he (Finset.mem_filter.mpr ⟨hc,p⟩)
  obtain ⟨factor, eqn⟩ := minWeight_dvd l c
  rw [eqn, coeff_X_pow_mul', if_neg (by have := high_of_zero hb hbmin hk hc h; omega)]

def conv (left right : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k+1), left i * right (k-i)

theorem coeff_conv (p q : Poly) (k : ℕ) : (p * q).coeff k = conv p.coeff q.coeff k := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) k

theorem conv_congr {a b c d : ℕ → ℚ} {k K : ℕ} (hk : k ≤ K)
    (ha : ∀ i ≤ K, a i = b i) (hc : ∀ i ≤ K, c i = d i) : conv a c k = conv b d k := by
  apply Finset.sum_congr rfl
  intro i hi
  have hr := Finset.mem_range.mp hi
  rw [ha i (by omega), hc (k-i) (by omega)]

def termJet (l c : Spine) (k : ℕ) : ℚ :=
  if weight c ≤ k then
    conv (conv (conv (jet l.1 c.1) (jet l.2.1 c.2.1))
      (jet l.2.2.1 c.2.2.1)) (jet l.2.2.2 c.2.2.2) (k-weight c)
  else 0

theorem termJet_eq {l c : Spine} {k : ℕ} (hc : c ∈ restricted) (hk : k ≤ 11) :
    (term l c).coeff k = termJet l c k := by
  obtain ⟨hpal, hp⟩ := Finset.mem_filter.mp hc
  obtain ⟨⟨h1,h2,h3,h4⟩, hn, _, ho⟩ := spines_iff.mp hpal
  obtain ⟨hp1,hp2,hp3,hp4⟩ := hp
  simp [palette] at h1 h2 h3 h4
  have top : 6 ≤ weight c := by dsimp [weight]; omega
  simp only [term, monomialSum, coeff_X_pow_mul', termJet]
  split_ifs with he
  · have small : k - weight c ≤ 5 := by omega
    rw [coeff_conv]
    apply conv_congr small
    · intro i hi
      rw [coeff_conv]
      apply conv_congr hi
      · intro j hj
        rw [coeff_conv]
        exact conv_congr hj (leaf_jet _ _ (by omega)) (leaf_jet _ _ (by omega))
      · exact leaf_jet _ _ (by omega)
    · exact leaf_jet _ _ (by omega)
  · rfl

theorem restricted_eq : restricted =
    {(1,2,1,2),(1,2,1,3),(1,2,3,1),(1,2,3,2),(1,3,1,2),(1,3,1,3),(1,3,2,1),(1,3,2,3),
     (2,1,2,1),(2,1,2,3),(2,1,3,1),(2,1,3,2),(2,3,1,2),(2,3,1,3),(2,3,2,1),(2,3,2,3),
     (3,1,2,1),(3,1,2,3),(3,1,3,1),(3,1,3,2),(3,2,1,2),(3,2,1,3),(3,2,3,1),(3,2,3,2)} := by
  decide

def words : List Spine :=
  [(1,2,1,2),(1,2,1,3),(1,2,3,1),(1,2,3,2),(1,3,1,2),(1,3,1,3),(1,3,2,1),(1,3,2,3),
   (2,1,2,1),(2,1,2,3),(2,1,3,1),(2,1,3,2),(2,3,1,2),(2,3,1,3),(2,3,2,1),(2,3,2,3),
   (3,1,2,1),(3,1,2,3),(3,1,3,1),(3,1,3,2),(3,2,1,2),(3,2,1,3),(3,2,3,1),(3,2,3,2)]

theorem sum_words (f : Spine → ℚ) : ∑ c ∈ restricted, f c = (words.map f).sum := by
  rw [show restricted = words.toFinset by decide]
  exact List.sum_toFinset f (by decide : words.Nodup)

theorem coeff_sum {l : Spine} {b k : ℕ} (hb : thick b l) (hbmin : 4 ≤ b)
    (hk : k ≤ b + 3) (hmax : k ≤ 11) :
    (ordinary l).coeff k = ∑ c ∈ restricted, termJet l c k := by
  rw [coeff_restricted hb hbmin hk]
  exact Finset.sum_congr rfl (fun _ hc => termJet_eq hc hmax)

end FourSpine
