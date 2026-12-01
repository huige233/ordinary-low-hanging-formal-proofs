import Chains.Deficit
import Chains.Rigidity
import Chains.Upper
import Chains.Edwards
import Chains.Group
import Chains.Joint
import Chains.Stability
import Chains.Width
import Chains.MultipleErasure
import Chains.Registers
import Chains.MersenneSlack

namespace Chains

def Optimal (signed : Bool) (depth target cost : Nat) : Prop :=
  Feasible signed 2 depth cost target ∧
  ∀ width work stock, Run signed width depth work stock → target ∈ stock → cost ≤ work

theorem minimum_rounds (run : Run signed width depth work stock) (hit : target ∈ stock)
    (large : 2^r < target) : r+1 ≤ depth := by
  have limit := (bounds run hit).2
  apply Classical.byContradiction
  intro small
  have le : 2^depth ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  omega

private theorem exclude (opt : Optimal s k n cost) (better : Feasible s width k budget n) :
    cost ≤ budget := by
  obtain ⟨w,stock,run,mem,le⟩ := better
  exact Nat.le_trans (opt.2 _ _ _ run mem) le

theorem signed_upper (hk : 4 ≤ k) (pos : 0 < n) (high : n ≤ 2^k) :
    Feasible true 2 k (2*k-discount (2^k-n)-1) n := by
  by_cases top : n = 2^k
  · subst n
    obtain ⟨_,run,mem,_⟩ := powers true 2 k (by decide)
    exact ⟨_,_,run,mem,by simp [discount]; omega⟩
  · cases k with
    | zero => omega
    | succ r => exact trim (sharp_pair hk pos high) top

theorem mersenne_optimal (hk : 2 ≤ k) :
    Optimal true k (2^k-1) (2*k-2) := by
  have cap : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  obtain ⟨_,_,run,mem,le⟩ := pure_upper hk (n := 2^k-1) (by omega) (by omega)
  refine ⟨⟨_,_,allow_subtraction run,mem,le⟩,?_⟩
  intro width work stock trace hit
  cases k with
  | zero => omega
  | succ r =>
    by_cases budget : work ≤ 2*(r+1)-2
    · have := (mersenne_rigid trace (by omega) hit budget).1; omega
    · omega

private theorem other_three (lo : 4 < n) (hi : n ≤ 8) (diff : n ≠ 7) :
    Feasible true 2 3 3 n := by
  have first : Run true 2 1 1 [2,1] := .step .start [2] (by
    simpa using (Gate.add (left := 1) (right := 1) (by simp) (by simp))) (by simp)
  have second : Run true 2 2 2 [4,2,1] := .step first [4] (by
    simpa using (Gate.add (left := 2) (right := 2) (by simp) (by simp))) (by simp)
  have h : Gate true [4,2,1] n := by
    have opts : n = 5 ∨ n = 6 ∨ n = 8 := by omega
    rcases opts with h|h|h <;> subst n
    · exact .add (left := 4) (right := 1) (by simp) (by simp)
    · exact .add (left := 4) (right := 2) (by simp) (by simp)
    · exact .add (left := 4) (right := 4) (by simp) (by simp)
  exact ⟨_,_,Run.step second [n] (by simpa using h) (by simp),by simp,by simp⟩

theorem highest_iff (hk : 3 ≤ k) (lo : 2^(k-1) < n) (hi : n ≤ 2^k) :
    Optimal true k n (2*k-2) ↔ n = 2^k-1 := by
  refine ⟨fun opt => ?_,fun eq => eq ▸ mersenne_optimal (by omega)⟩
  apply Classical.byContradiction
  intro diff
  by_cases tiny : k = 3
  · subst k
    have := exclude opt (other_three lo hi diff)
    omega
  · have pos := Nat.two_pow_pos (k-1)
    have hit := signed_upper (k := k) (n := n) (by omega) (by omega) hi
    have bound := exclude opt hit
    unfold discount at bound
    (repeat' split at bound) <;> omega

theorem second_iff (hk : 4 ≤ k) (lo : 2^(k-1) < n) (hi : n ≤ 2^k) (diff : n ≠ 2^k-1) :
    Optimal true k n (2*k-3) ↔ 2^k-n = 2 ∨ 2^k-n = 3 ∨ 2^k-n = 5 := by
  have pos := Nat.two_pow_pos (k-1)
  have upper := signed_upper (n := n) hk (by omega) hi
  have nonone : 2^k-n ≠ 1 := by omega
  refine ⟨fun opt => ?_,fun special => ?_⟩
  · have bound := exclude opt upper
    unfold discount at bound
    (repeat' split at bound) <;> omega
  · rw [show discount (2^k-n) = 2 by simp [discount,nonone,special]] at upper
    refine ⟨upper,?_⟩
    intro width w stock run mem
    by_cases base : k = 4
    · subst k
      have bound := Small.small_bound run (by decide) mem mem
      have vals : n = 14 ∨ n = 13 ∨ n = 11 := by change 16-n = 2 ∨ 16-n = 3 ∨ 16-n = 5 at special; omega
      rcases vals with h|h|h <;> subst n <;> exact bound
    · have bound := deficit_lower run (by omega) mem (deficit := 2^k-n) (by omega) (by omega) (by omega)
      rcases special with h|h|h <;> rw [h] at bound <;> simp [allowance] at bound <;> omega

theorem separation (hk : 5 ≤ k) :
    Optimal false k (2^k-9) (2*k-3) ∧ Optimal true k (2^k-9) (2*k-4) := by
  have cap : 32 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have upper := signed_single_zero (j := 3) (by decide) hk
  constructor
  · refine ⟨pure_nine_upper hk,?_⟩
    intro width w stock run hit
    have bound := deficit_lower run hk hit (deficit := 9) (by omega) (by decide) (by decide)
    simp [allowance] at bound; omega
  · refine ⟨upper,?_⟩
    intro width w stock run hit
    have bound := deficit_lower run hk hit (deficit := 9) (by omega) (by decide) (by decide)
    simp [allowance] at bound; omega

theorem separation_seventeen (hk : 7 ≤ k) :
    Optimal false k (2^k-17) (2*k-3) ∧ Optimal true k (2^k-17) (2*k-5) := by
  constructor
  · refine ⟨pure_seventeen_upper (by omega),?_⟩
    intro width work stock run hit
    have lower := Joint.from_seven run hk ⟨17,by decide⟩ (Or.inl rfl) hit
    change 11+2*(k-7) ≤ work at lower
    omega
  · refine ⟨signed_single_zero (j := 4) (by decide) (by omega),?_⟩
    intro width work stock run hit
    have lower := Joint.from_seven run hk ⟨17,by decide⟩ (Or.inl rfl) hit
    change 9+2*(k-7) ≤ work at lower
    omega

theorem forty_seven : Optimal false 6 47 8 ∧ Optimal true 6 47 7 := by
  constructor
  · exact ⟨pure_forty_seven_upper,fun _ _ _ run hit => Joint.six_single run ⟨17,by decide⟩ hit⟩
  · exact ⟨signed_single_zero (j := 4) (by decide) (by decide : 4+2 ≤ 6),
      fun _ _ _ run hit => Joint.six_single run ⟨17,by decide⟩ hit⟩

theorem third_iff (hk : 6 ≤ k) (lo : 2^(k-1) < n) (hi : n ≤ 2^k) :
    Optimal true k n (2*k-4) ↔ 2^k-n ∈ thirdDeficits := by
  let d := 2^k-n
  have pos : 0 < n := by have := Nat.two_pow_pos (k-1); omega
  have back : 2^k-d = n := by dsimp [d]; omega
  refine ⟨fun opt => ?_,fun special => ?_⟩
  · apply Classical.byContradiction
    intro outside
    by_cases top : n = 2^k
    · obtain ⟨stock,run,mem,_⟩ := powers true 2 k (by decide)
      have lower := opt.2 _ _ _ run (top ▸ mem)
      omega
    by_cases one : d = 1
    · have eq : n = 2^k-1 := by omega
      have bound := exclude (mersenne_optimal (k := k) (by omega)) (eq ▸ opt.1)
      omega
    by_cases second : d = 2 ∨ d = 3 ∨ d = 5
    · have result := (second_iff (by omega : 4 ≤ k) lo hi (by omega)).mpr second
      have bound := exclude result opt.1
      omega
    have lowerTiers : d ∉ upperTiers := by simp_all [upperTiers,d]
    have pair := outside_pair hk pos hi lowerTiers
    cases k with
    | zero => omega
    | succ r =>
      have bound := exclude opt (trim pair top)
      omega
  · change d ∈ thirdDeficits at special
    have facts : d < 22 ∧ d ≠ 17 ∧ discount d = 3 := by
      simp [thirdDeficits] at special
      unfold discount
      (repeat' split) <;> omega
    have upper := signed_upper (by omega : 4 ≤ k) pos hi
    change Feasible true 2 k (2*k-discount d-1) n at upper
    rw [facts.2.2] at upper
    refine ⟨by simpa only [Nat.sub_sub] using upper,?_⟩
    intro width work stock run hit
    have target : 2^k-d ∈ stock := back ▸ hit
    by_cases base : k = 6
    · subst k
      have lower := Joint.six_single run ⟨d,facts.1⟩ target
      simpa [Joint.singleCost,facts.2.1,special] using lower
    · have lower := Joint.from_seven run (by omega) ⟨d,facts.1⟩ (Or.inr ⟨rfl,special⟩) target
      simp only [facts.2.1,if_false] at lower
      omega

theorem fixed_deficit_band (s : Bool) (hk : 7 ≤ k) (pos : 0 < d) (small : d ≤ 33) :
    Optimal s k (2^k-d) (Stability.atSeven s d + 2*(k-7)) := by
  exact ⟨band_upper s hk pos small, fun _ _ _ run hit =>
    Stability.single_lower run hk ⟨d,by omega⟩ pos hit⟩

private theorem least_of_optimal (opt : Optimal s k n cost) (allows : WidthAllows bound 2) :
    LeastWork s bound k n cost := by
  obtain ⟨paid,stock,run,hit,le⟩ := opt.1
  have same := Nat.le_antisymm le (opt.2 _ _ _ run hit)
  refine ⟨same ▸ (show WorkAt s bound k n paid from ⟨2,stock,allows,run,hit⟩),?_⟩
  rintro _ ⟨_,_,_,other,member⟩
  exact opt.2 _ _ _ other member

private theorem work_le_slots (run : Run s lanes k work stock) : work ≤ k*lanes := by
  induction run with
  | start => simp
  | step _ batch _ fits ih => rw [Nat.succ_mul]; omega

private theorem seven_serial : ∀ (s : Bool) (d : Fin 34), 0 < d.val →
    7 ≤ Stability.atSeven s d.val ∧ (Stability.atSeven s d.val ≤ 7 → d.val = 32) := by decide +kernel

theorem band_width_frontier (s : Bool) (hk : 7 ≤ k) (pos : 0 < d) (small : d ≤ 33) :
    Width.Matches s cap k (2^k-d) ↔ 2 ≤ cap ∨ (cap = 1 ∧ k = 7 ∧ d = 32) := by
  have opt := fixed_deficit_band s hk pos small
  have free := least_of_optimal (bound := none) opt trivial
  constructor
  · rintro ⟨_,_,limited⟩
    by_cases wide : 2 ≤ cap
    · exact Or.inl wide
    right
    obtain ⟨lanes,_,fit,run,hit⟩ := limited.1
    change lanes ≤ cap at fit
    have slots := work_le_slots run
    have lower := opt.2 _ _ _ run hit
    obtain ⟨base,unique⟩ := seven_serial s ⟨d,by omega⟩ pos
    change 7 ≤ Stability.atSeven s d at base
    change Stability.atSeven s d ≤ 7 → d = 32 at unique
    rcases (show lanes = 0 ∨ lanes = 1 by omega) with zero|one
    · simp [zero] at slots; omega
    · simp [one] at slots; exact ⟨by omega,by omega,unique (by omega)⟩
  · rintro (wide|⟨rfl,rfl,rfl⟩)
    · exact ⟨_,free,least_of_optimal opt wide⟩
    · change LeastWork s none 7 96 7 at free
      exact ⟨7,free,Width.optimal_at_width free (by decide) (by decide)⟩

theorem fixed_deficit_step (s : Bool) (hk : 7 ≤ k) (pos : 0 < d) (small : d ≤ 33)
    (opt : Optimal s k (2^k-d) cost) : Optimal s (k+1) (2^(k+1)-d) (cost+2) := by
  have now := fixed_deficit_band s hk pos small
  have h₁ := exclude opt now.1
  have h₂ := exclude now opt.1
  have later := fixed_deficit_band s (by omega : 7 ≤ k+1) pos small
  rwa [show Stability.atSeven s d + 2*(k+1-7) = cost+2 by omega] at later

theorem separation_thirty_three (hk : 7 ≤ k) :
    Optimal false k (2^k-33) (2*k-4) ∧ Optimal true k (2^k-33) (2*k-6) := by
  have pure := fixed_deficit_band false hk (d := 33) (by decide) (by decide)
  have signed := fixed_deficit_band true hk (d := 33) (by decide) (by decide)
  change Optimal false k _ (10+2*(k-7)) at pure
  change Optimal true k _ (8+2*(k-7)) at signed
  exact ⟨(show 10+2*(k-7) = 2*k-4 by omega) ▸ pure, (show 8+2*(k-7) = 2*k-6 by omega) ▸ signed⟩

end Chains
