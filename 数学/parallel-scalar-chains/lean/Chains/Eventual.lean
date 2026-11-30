import Chains.DepthShift
import Chains.Upper

namespace Chains

theorem allow_subtraction (run : Run false width depth work stock) :
    Run true width depth work stock := by
  induction run with
  | start => exact .start
  | step _ batch legal fits ih =>
    apply Run.step ih batch _ fits
    intro v hv
    cases legal v hv with
    | add a b => exact .add a b
    | sub h _ _ _ => contradiction

def WidthAllows (bound : Option Nat) (width : Nat) : Prop :=
  match bound with
  | none => True
  | some limit => width ≤ limit

def WorkAt (s : Bool) (bound : Option Nat) (depth target cost : Nat) : Prop :=
  ∃ width stock, WidthAllows bound width ∧ Run s width depth cost stock ∧ target ∈ stock

def LeastWork (s : Bool) (bound : Option Nat) (depth target cost : Nat) : Prop :=
  WorkAt s bound depth target cost ∧ ∀ paid, WorkAt s bound depth target paid → cost ≤ paid

def stabilityThreshold (d : Nat) := 5*(d.log2+1)+1

private theorem serial_inputs (run : Run s 1 k work stock) (left : a ∈ stock) (right : b ∈ stock)
    (distinct : a ≠ b) : 2*a ≤ 2^k ∨ 2*b ≤ 2^k := by
  cases run with
  | start => simp_all
  | @step r paid old prior batch _ fits =>
    rw [Nat.pow_succ]
    rcases List.mem_append.mp left with newA|oldA
    · rcases List.mem_append.mp right with newB|oldB
      · have := distinct_cost newA newB distinct; omega
      · have := (bounds prior oldB).2; omega
    · have := (bounds prior oldA).2; omega

theorem serial_ceiling_gap (run : Run s 1 k work stock) (hit : n ∈ stock) :
    n = 2^k ∨ 4*n ≤ 3*2^k := by
  induction run generalizing n with
  | start => simp_all
  | @step r paid old prior batch legal _ ih =>
    rw [Nat.pow_succ]
    rcases List.mem_append.mp hit with new|mem
    · cases legal n new with
      | @add a b left right =>
        by_cases eq : a = b
        · subst b; have := ih left; omega
        · have := serial_inputs prior left right eq
          have := (bounds prior left).2; have := (bounds prior right).2; omega
      | sub _ left _ _ => have := (bounds prior left).2; omega
    · have := (bounds prior mem).2; omega

private theorem least_exists {predicate : Nat → Prop} (mem : predicate paid) :
    ∃ cost, predicate cost ∧ ∀ other, predicate other → cost ≤ other := by
  induction paid using Nat.strongRecOn with
  | ind paid ih =>
    by_cases less : ∃ other, other < paid ∧ predicate other
    · obtain ⟨other,lt,hit⟩ := less
      exact ih other lt hit
    · exact ⟨paid,mem,fun other hit => by
        apply Nat.le_of_not_gt
        exact fun lt => less ⟨other,lt,hit⟩⟩

private theorem binary_work (s : Bool) (allows : WidthAllows bound 2) (hk : 2 ≤ k)
    (pos : 0 < n) (hi : n ≤ 2^k) : ∃ cost, WorkAt s bound k n cost ∧ cost ≤ 2*k-2 := by
  obtain ⟨paid,stock,run,mem,budget⟩ := pure_upper hk pos hi
  refine ⟨paid,⟨2,stock,allows,?_,mem⟩,budget⟩
  cases s
  · exact run
  · exact allow_subtraction run

theorem least_binary_work (s : Bool) (allows : WidthAllows bound 2) (hk : 2 ≤ k)
    (pos : 0 < n) (hi : n ≤ 2^k) : ∃ cost, LeastWork s bound k n cost ∧ cost ≤ 2*k-2 := by
  obtain ⟨_,witness,cheap⟩ := binary_work s allows hk pos hi
  obtain ⟨cost,attains,lower⟩ := least_exists witness
  exact ⟨cost,⟨attains,lower⟩,Nat.le_trans (lower _ witness) cheap⟩

private theorem target_bounds (hk : stabilityThreshold d ≤ k) : 2 ≤ k ∧ d < 2^k := by
  unfold stabilityThreshold at hk
  exact ⟨by omega, Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem eventual_deficit_step (s : Bool) (allows : WidthAllows bound 2) (pos : 0 < d)
    (hk : stabilityThreshold d ≤ k) (opt : LeastWork s bound k (2^k-d) cost) :
    LeastWork s bound (k+1) (2^(k+1)-d) (cost+2) := by
  obtain ⟨depth,hi⟩ := target_bounds hk
  obtain ⟨witness,upper,cheap⟩ := binary_work s allows depth (by omega : 0 < 2^k-d) (by omega)
  have budget := Nat.le_trans (opt.2 _ upper) cheap
  obtain ⟨width,stock,hw,run,hit⟩ := opt.1
  obtain ⟨paid,other,longer,present,le⟩ :=
    (DepthShift.shift_cheap run pos Nat.lt_log2_self hk budget hit).2
  have lower (amount : Nat) (candidate : WorkAt s bound (k+1) (2^(k+1)-d) amount) : cost+2 ≤ amount := by
    by_cases small : amount ≤ 2*(k+1)-2
    · obtain ⟨lanes,values,fit,next,member⟩ := candidate
      obtain ⟨used,old,short,retained,saved⟩ :=
        (DepthShift.shift_cheap next pos Nat.lt_log2_self (Nat.le_succ_of_le hk) small member).1
      have before := opt.2 _ ⟨lanes,old,fit,short,retained⟩
      omega
    · omega
  have witness' : WorkAt s bound (k+1) (2^(k+1)-d) paid := ⟨width,other,hw,longer,present⟩
  have eq := Nat.le_antisymm le (lower _ witness')
  exact ⟨eq ▸ witness',lower⟩

theorem fixed_deficit_eventually (s : Bool) (bound : Option Nat) (allows : WidthAllows bound 2)
    (pos : 0 < d) : ∃ initial, ∀ k, stabilityThreshold d ≤ k →
      LeastWork s bound k (2^k-d) (initial + 2*(k-stabilityThreshold d)) := by
  obtain ⟨depth,hi⟩ := target_bounds (Nat.le_refl (stabilityThreshold d))
  obtain ⟨initial,optimal,_⟩ := least_binary_work s allows depth (by omega : 0 < 2^(stabilityThreshold d)-d) (by omega)
  refine ⟨initial,fun k hk => ?_⟩
  induction hk with
  | refl => simpa using optimal
  | @step k hk ih =>
    have next := eventual_deficit_step s allows pos hk ih
    simpa only [Nat.succ_sub hk,Nat.mul_succ,Nat.add_assoc] using next

end Chains
