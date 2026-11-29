import Chains.Model

namespace Chains

def ladder : Nat → List Nat
  | 0 => [1]
  | 1 => [2,1]
  | r+2 => 2^(r+2) :: (2^(r+2)-1) :: ladder (r+1)

private theorem needed (prior : Run signed width r w stock) (hr : 1 ≤ r)
    (g : Gate signed stock (2^(r+1)-1)) : 2^r ∈ stock ∧ 2^r-1 ∈ stock := by
  have cap : 2 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  obtain ⟨a,ha,b,hb,e⟩ := high_parents prior (by rw [Nat.pow_succ]; omega) g
  have := (bounds prior ha).2
  have := (bounds prior hb).2
  rw [Nat.pow_succ] at e
  have : (a = 2^r ∧ b = 2^r-1) ∨ (b = 2^r ∧ a = 2^r-1) := by omega
  rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all

private theorem singleton_of_mem {batch : List Nat} (h : n ∈ batch) (len : batch.length ≤ 1) :
    batch = [n] := by
  cases batch with
  | nil => simp at h
  | cons a tail => cases tail <;> simp_all

private theorem two_members {batch : List Nat} (ha : a ∈ batch) (hb : b ∈ batch)
    (diff : a ≠ b) (len : batch.length ≤ 2) :
    ∀ x, x ∈ batch ↔ x = a ∨ x = b := by
  cases batch with
  | nil => simp at ha
  | cons first rest =>
    cases rest with
    | nil => simp_all
    | cons second tail =>
      cases tail <;> simp_all <;> grind

private theorem pair_rigid (run : Run signed width k work stock) (hk : 1 ≤ k)
    (hi : 2^k ∈ stock) (lo : 2^k-1 ∈ stock) (budget : work ≤ 2*k-1) :
    work = 2*k-1 ∧ ∀ x, x ∈ stock ↔ x ∈ ladder k := by
  induction run with
  | start => omega
  | @step r w old prior batch legal fits ih =>
    cases r with
    | zero =>
      cases prior
      have top : 2 ∈ batch := by simpa using hi
      have len : batch.length ≤ 1 := by omega
      rw [singleton_of_mem top len]
      exact ⟨rfl,fun _ => Iff.rfl⟩
    | succ r =>
      let cap := 2^(r+1)
      have capLarge : 2 ≤ cap := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r+1)
      have scale : 2^(r+1+1) = cap*2 := Nat.pow_succ ..
      have fresh {v : Nat} (m : v ∈ batch ++ old) (large : cap < v) : v ∈ batch := by
        rcases List.mem_append.mp m with h|h
        · exact h
        · have lim : v ≤ cap := (bounds prior h).2; omega
      have top := fresh hi (by omega)
      have near := fresh lo (by omega)
      have diff : 2^(r+1+1) ≠ 2^(r+1+1)-1 := by omega
      have count := distinct_cost top near diff
      obtain ⟨pt,pn⟩ := needed prior (by omega) (legal _ near)
      obtain ⟨cost,stockEq⟩ := ih (by omega) pt pn (by omega)
      have members := two_members top near diff (by omega)
      refine ⟨by omega,fun x => ?_⟩
      simp only [List.mem_append, members,stockEq,ladder,List.mem_cons]
      exact or_assoc

theorem mersenne_rigid (run : Run signed width (r+1) work stock) (hr : 1 ≤ r)
    (mem : 2^(r+1)-1 ∈ stock) (budget : work ≤ 2*(r+1)-2) :
    work = 2*(r+1)-2 ∧ ∀ x, x ∈ stock ↔ x ∈ (2^(r+1)-1) :: ladder r := by
  cases run with
  | @step _ w old prior batch legal _ =>
    have cap : 2 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    rcases List.mem_append.mp mem with fresh | oldMem
    · have count := List.length_pos_of_mem fresh
      obtain ⟨top,near⟩ := needed prior hr (legal _ fresh)
      obtain ⟨cost,stockEq⟩ := pair_rigid prior hr top near (by omega)
      rw [singleton_of_mem fresh (by omega)]
      exact ⟨by simp; omega,by simp [stockEq]⟩
    · have := (bounds prior oldMem).2
      rw [Nat.pow_succ] at this
      omega

end Chains
