import Chains.Model
import Chains.StabilityTable

namespace Chains

def PairAt (signed : Bool) (depth target budget : Nat) : Prop :=
  ∃ work stock, Run signed 2 depth work stock ∧ 2^depth ∈ stock ∧ target ∈ stock ∧ work ≤ budget

theorem powers (signed : Bool) (width depth : Nat) (hw : 1 ≤ width) :
    ∃ stock, Run signed width depth depth stock ∧ 2^depth ∈ stock ∧ 1 ∈ stock := by
  induction depth with
  | zero => exact ⟨[1], .start, by decide, by decide⟩
  | succ r ih =>
    obtain ⟨stock,run,top,one⟩ := ih
    have step := Run.step run [2^r+2^r] (by simpa using Gate.add top top) hw
    exact ⟨_,step,by simp [Nat.pow_succ]; omega,by simp [one]⟩

private theorem extend_low (p : PairAt s r n budget) :
    PairAt s (r+1) n (budget+1) := by
  obtain ⟨w,stock,run,top,mem,cost⟩ := p
  have step := Run.step run [2^r+2^r] (by simpa using Gate.add top top) (by simp)
  exact ⟨_,_,step,by simp [Nat.pow_succ]; omega,by simp [mem],by simp; omega⟩

theorem extend_high (p : PairAt s r n budget) :
    PairAt s (r+1) (2^r+n) (budget+2) := by
  obtain ⟨w,stock,run,top,mem,cost⟩ := p
  have step := Run.step run [2^r+2^r,2^r+n] (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with h|h <;> subst v
    · exact .add top top
    · exact .add top mem) (by simp)
  exact ⟨_,_,step,by simp [Nat.pow_succ]; omega,by simp,by simp; omega⟩

theorem pair_mono (p : PairAt s r n budget) (le : budget ≤ extra) :
    PairAt s r n extra := by
  obtain ⟨w,stock,run,top,mem,cost⟩ := p
  exact ⟨_,_,run,top,mem,by omega⟩

theorem trim (pair : PairAt s (r+1) n budget) (diff : n ≠ 2^(r+1)) :
    Feasible s 2 (r+1) (budget-1) n := by
  obtain ⟨_,_,run,top,mem,cost⟩ := pair
  cases run with
  | @step _ w stock prior batch legal fits =>
    have fresh : 2^(r+1) ∈ batch := by
      rcases List.mem_append.mp top with h|h
      · exact h
      · have impossible := (bounds prior h).2
        have := Nat.two_pow_pos r
        rw [Nat.pow_succ] at impossible
        omega
    rcases List.mem_append.mp mem with h|h
    · have two := distinct_cost h fresh diff
      exact ⟨_,_,Run.step prior [n] (by simpa using legal n h) (by simp),by simp,by simp; omega⟩
    · have one : 1 ≤ batch.length := by cases batch <;> simp_all
      exact ⟨_,_,Run.step prior [] (by simp) (by decide),by simpa,by simp; omega⟩

def discount (deficit : Nat) : Nat :=
  if deficit = 1 then 1 else if deficit = 2 ∨ deficit = 3 ∨ deficit = 5 then 2 else 3

private def reachable (s : Bool) (stock : List Nat) (v : Nat) : Bool :=
  stock.any fun a => stock.any fun b => v == a+b || (s && b<a && v == a-b)

private theorem gate_of_check (ok : reachable s stock v) : Gate s stock v := by
  simp only [reachable,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq] at ok
  obtain ⟨a,ha,b,hb,h|⟨⟨hs,lt⟩,h⟩⟩ := ok
  · subst v; exact .add ha hb
  · subst v; exact .sub hs ha hb lt

private def replay (s : Bool) : List (List Nat) → Option (Nat × List Nat)
  | [] => some (0,[1])
  | batch :: prior => do
    let (w,stock) ← replay s prior
    if batch.length ≤ 2 ∧ ∀ v ∈ batch, reachable s stock v = true then
      some (w+batch.length,batch++stock)
    else none

private theorem replay_sound (h : replay s schedule = some (w,stock)) :
    Run s 2 schedule.length w stock := by
  induction schedule generalizing w stock with
  | nil => simp [replay] at h; obtain ⟨rfl,rfl⟩ := h; exact .start
  | cons batch prior ih =>
    cases eq : replay s prior with
    | none => simp [replay,eq] at h
    | some result =>
      obtain ⟨cost,old⟩ := result
      by_cases ok : batch.length ≤ 2 ∧ ∀ v ∈ batch, reachable s old v = true
      · obtain ⟨hw,hg⟩ := ok
        simp [replay,eq,hw] at h
        obtain ⟨_,rfl,rfl⟩ := h
        exact .step (ih eq) batch (fun v hv => gate_of_check (hg v hv)) hw
      · simp [replay,eq,ok] at h

private def baseSchedule : Nat → List (List Nat)
  | 1 | 2 | 4 | 8 | 16 => [[16],[8],[4],[2]]
  | 3 => [[16],[8],[4,3],[2]]
  | 5 => [[16],[8,5],[4],[2]]
  | 6 => [[16],[8,6],[4],[2]]
  | 7 => [[16,7],[8],[4],[2]]
  | 9 => [[16,9],[8],[4],[2]]
  | 10 => [[16,10],[8],[4],[2]]
  | 11 => [[16,11],[8],[4,3],[2]]
  | 12 => [[16,12],[8],[4],[2]]
  | 13 => [[16,13],[8,5],[4],[2]]
  | 14 => [[16,14],[8,6],[4],[2]]
  | _ => [[16,15],[8,7],[4,3],[2]]

private theorem base_checked (n : Fin 17) (hp : 0 < n.val) :
    (baseSchedule n).length = 4 ∧
    ((replay true (baseSchedule n)).any fun (w,stock) =>
      16 ∈ stock && n.val ∈ stock && w ≤ 8-discount (16-n.val)) = true := by
  revert n
  decide +kernel

theorem sharp_pair {r n : Nat} (hr : 4 ≤ r) (pos : 0 < n) (le : n ≤ 2^r) :
    PairAt true r n (2*r-discount (2^r-n)) := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    by_cases base : r = 3
    · subst r
      have result := base_checked ⟨n,by change n ≤ 16 at le; omega⟩ pos
      obtain ⟨len,h⟩ := result
      cases eq : replay true (baseSchedule n) with
      | none => simp [eq] at h
      | some val =>
        obtain ⟨w,stock⟩ := val
        simp [eq] at h
        have run := replay_sound eq
        rw [len] at run
        exact ⟨_,_,run,h.1.1,h.1.2,h.2⟩
    · have minr : 4 ≤ r := by omega
      have cap : 16 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) minr
      rw [Nat.pow_succ] at le ⊢
      by_cases lo : n ≤ 2^r
      · by_cases near : 2^r-n = 1
        · obtain ⟨stock,run,top,one⟩ := powers true 2 r (by decide)
          have hn : n = 2^r-1 := by omega
          have step := Run.step run [2^r+2^r,n] (by
            intro v hv
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
            rcases hv with h|h <;> subst v
            · exact .add top top
            · rw [hn]; exact .sub rfl top one (by omega)) (by simp)
          exact ⟨_,_,step,by simp [Nat.pow_succ]; omega,by simp,by simp [discount]; (repeat' split) <;> omega⟩
        · apply pair_mono (extend_low (ih minr pos lo))
          simp only [discount]
          (repeat' split) <;> omega
      · have low := ih minr (n := n-2^r) (by omega) (by omega)
        have high := extend_high low
        rw [show 2^r+(n-2^r) = n by omega] at high
        apply pair_mono high
        rw [show 2^r-(n-2^r) = 2^r*2-n by omega]
        unfold discount
        (repeat' split) <;> omega

theorem pure_pair (hr : 1 ≤ r) (pos : 0 < n) (le : n ≤ 2^r) :
    PairAt false r n (2*r-1) := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      obtain ⟨stock,run,top,one⟩ := powers false 2 1 (by decide)
      have : n = 1 ∨ n = 2 := by change n ≤ 2 at le; omega
      exact ⟨_,_,run,top,by rcases this with h|h <;> subst n <;> assumption,by decide⟩
    | succ r =>
      let cap := 2^(r+1)
      change n ≤ 2^(r+1+1) at le
      rw [Nat.pow_succ] at le
      change n ≤ cap*2 at le
      by_cases lo : n ≤ cap
      · exact pair_mono (extend_low (ih (by omega) pos lo)) (by omega)
      · have h := extend_high (ih (by omega) (n := n-cap) (by omega) (by omega))
        change PairAt false _ (cap+(n-cap)) _ at h
        rw [show cap+(n-cap) = n by omega] at h
        exact pair_mono h (by omega)

theorem pure_upper (hr : 2 ≤ r) (pos : 0 < n) (le : n ≤ 2^r) :
    Feasible false 2 r (2*r-2) n := by
  by_cases top : n = 2^r
  · obtain ⟨stock,run,mem,_⟩ := powers false 2 r (by decide)
    exact ⟨_,_,run,top ▸ mem,by omega⟩
  · cases r with
    | zero => omega
    | succ r => exact trim (pure_pair (by omega) pos le) top

theorem serial_mersenne (hr : 1 ≤ r) : Feasible true 1 (r+1) (r+1) (2^r-1) := by
  obtain ⟨stock,run,mem,one⟩ := powers true 1 r (by decide)
  have large : 2 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have step := Run.step run [2^r-1] (by simpa using Gate.sub rfl mem one (by omega)) (by simp)
  exact ⟨_,_,step,by simp,by simp⟩

private theorem propagate (seed : PairAt s base (2^base-d) budget) (hd : d ≤ 2^base)
    (le : base ≤ r) : PairAt s r (2^r-d) (budget+2*(r-base)) := by
  induction le with
  | refl => simpa using seed
  | @step r hr ih =>
    have cap : 2^base ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    have next := extend_high ih
    rw [Nat.pow_succ,show 2^r*2-d = 2^r+(2^r-d) by omega]
    apply pair_mono next
    change budget + 2*(r-base) + 2 ≤ budget + 2*(r.succ-base)
    simp only [Nat.succ_sub hr, Nat.mul_succ, Nat.add_assoc, Nat.le_refl]

theorem signed_single_zero (hj : 3 ≤ j) (hk : j+2 ≤ k) :
    Feasible true 2 k (2*k-1-j) (2^k-(2^j+1)) := by
  obtain ⟨stock,run,top,one⟩ := powers true 2 j (by decide)
  have large : 8 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have step := Run.step run [2^j+2^j,2^j-1] (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with h|h <;> subst v
    · exact .add top top
    · exact .sub rfl top one (by omega)) (by simp)
  have seed : PairAt true (j+1) (2^(j+1)-(2^j+1)) (j+2) :=
    ⟨_,_,step,by simp [Nat.pow_succ]; omega,by
      rw [Nat.pow_succ,show 2^j*2-(2^j+1) = 2^j-1 by omega]; simp,by simp⟩
  have pair := propagate seed (by rw [Nat.pow_succ]; omega) (r := k) (by omega)
  cases k with
  | zero => omega
  | succ k =>
    have cap := Nat.two_pow_pos (k+1)
    have sol := trim pair (by omega)
    rwa [show j+2+2*(k+1-(j+1))-1 = 2*(k+1)-1-j by omega] at sol

private theorem offset_eleven_seed : PairAt false 5 (2^5-11) 7 := by
  have run := replay_sound (show replay false [[32,21],[16,5],[8],[4],[2]] =
    some (7,[32,21,16,5,8,4,2,1]) by decide)
  exact ⟨_,_,run,by decide,by decide,by decide⟩

private theorem offset_eleven_tail (large : 11 ≤ 2^r) (p : PairAt false r (2^r-11) budget) :
    Feasible false 2 (r+2) (budget+3) (2^(r+2)-33) := by
  obtain ⟨w,stock,run,top,mem,cost⟩ := p
  let first := 2^r-11 + (2^r-11)
  let second := 2^r + (2^r-11)
  have step := Run.step run [first,second] (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with h|h <;> subst v
    · exact .add mem mem
    · exact .add top mem) (by simp)
  let target := first+second
  have final := Run.step step [target] (by
    simpa [target] using (Gate.add (left := first) (right := second) (by simp) (by simp))) (by simp)
  have eq : 2^(r+2)-33 = target := by dsimp [target,first,second]; rw [Nat.pow_succ,Nat.pow_succ]; omega
  exact ⟨_,_,final,by simp [eq],by simp; omega⟩

theorem pure_thirty_three_upper (hk : 7 ≤ k) :
    Feasible false 2 k (2*k-4) (2^k-33) := by
  have pair := propagate offset_eleven_seed (by decide) (r := k-2) (by omega)
  have cap : 32 ≤ 2^(k-2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ k-2)
  have tail := offset_eleven_tail (by omega) pair
  rwa [show k-2+2 = k by omega, show 7+2*(k-2-5)+3 = 2*k-4 by omega] at tail

theorem signed_thirty_three_upper (hk : 7 ≤ k) :
    Feasible true 2 k (2*k-6) (2^k-33) := by
  have upper := signed_single_zero (j := 5) (by decide) (by omega)
  simpa [show 2^5 = 32 by decide] using upper

private def bandSchedule (s : Bool) (d : Nat) : List (List Nat) :=
  let n := 64-d
  let powers := (List.range 6).reverse.map fun i => 2^(i+1)
  if s && d ∈ [9,17,18,25] then
    let extra := match d with
      | 9 => [55,23,7,0,0,0]
      | 17 => [47,15,0,0,0,0]
      | 18 => [46,14,0,0,0,0]
      | _ => [39,7,0,0,0,0]
    powers.zipWith (fun top v => if v = 0 then [top] else [top,v]) extra
  else powers.map fun top =>
    let residue := n % top
    if residue > top/2 then [top,residue] else [top]

private theorem bandSeed (s : Bool) (d : Fin 33) (pos : 0 < d.val) :
    PairAt s 6 (64-d.val) (Stability.atSeven s d - 1) := by
  have checked : ∀ (mode : Bool) (offset : Fin 33), 0 < offset.val →
      (bandSchedule mode offset).length = 6 ∧
      ((replay mode (bandSchedule mode offset)).any fun (w,stock) =>
        64 ∈ stock && 64-offset.val ∈ stock && w+1 ≤ Stability.atSeven mode offset) = true := by
    decide +kernel
  obtain ⟨len,h⟩ := checked s d pos
  cases eq : replay s (bandSchedule s d) with
  | none => simp [eq] at h
  | some result =>
    obtain ⟨w,stock⟩ := result
    simp [eq] at h
    have run := replay_sound eq
    rw [len] at run
    exact ⟨_,_,run,h.1.1,h.1.2,by omega⟩

theorem band_upper (s : Bool) (hk : 7 ≤ k) (hd : 0 < d) (limit : d ≤ 33) :
    Feasible s 2 k (Stability.atSeven s d + 2*(k-7)) (2^k-d) := by
  by_cases last : d = 33
  · subst d
    cases s
    · simpa only [show Stability.atSeven false 33 + 2*(k-7) = 2*k-4 by
        change 10 + 2*(k-7) = 2*k-4; omega] using pure_thirty_three_upper hk
    · simpa only [show Stability.atSeven true 33 + 2*(k-7) = 2*k-6 by
        change 8 + 2*(k-7) = 2*k-6; omega] using signed_thirty_three_upper hk
  · let offset : Fin 33 := ⟨d,by omega⟩
    have seed := bandSeed s offset hd
    have enough : 1 ≤ Stability.atSeven s d := by
      have finite : ∀ (mode : Bool) (n : Fin 33), 0 < n.val → 1 ≤ Stability.atSeven mode n := by decide
      exact finite s offset hd
    cases k with
    | zero => omega
    | succ r =>
      have pair := propagate (base := 6) (d := d) seed (by change d ≤ 64; omega) (r := r+1) (by omega)
      have cap : 64 ≤ 2^(r+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ r+1)
      have sol := trim pair (by omega)
      rwa [show Stability.atSeven s offset - 1 + 2*(r+1-6) - 1 =
        Stability.atSeven s d + 2*(r+1-7) by dsimp [offset]; omega] at sol

theorem pure_nine_upper (hk : 5 ≤ k) : Feasible false 2 k (2*k-3) (2^k-9) := by
  let schedule := [[32,23],[16],[8,7],[4,3],[2]]
  have run := replay_sound (show replay false schedule = some (8,[32,23,16,8,7,4,3,2,1]) by decide)
  have seed : PairAt false 5 (2^5-9) 8 := ⟨_,_,run,by decide,by decide,by decide⟩
  have pair := propagate seed (by decide) hk
  cases k with
  | zero => omega
  | succ r =>
    have cap := Nat.two_pow_pos (r+1)
    have sol := trim pair (by omega)
    rwa [show 8+2*(r+1-5)-1 = 2*(r+1)-3 by omega] at sol

def thirdDeficits : List Nat := [4,6,7,9,10,11,13,19,21]

def upperTiers : List Nat := [1,2,3,5] ++ thirdDeficits

private def sixSchedule (n : Nat) : List (List Nat) :=
  [64,n] :: (match n with
    | 22 | 23 | 25 | 26 | 56 => [[32,24],[16],[8],[4],[2]]
    | 21 | 27 | 37 => [[32],[16],[8,5],[4],[2]]
    | 38 => [[32],[16],[8,6],[4],[2]]
    | 39 => [[32],[16,7],[8],[4],[2]]
    | 41 => [[32],[16,9],[8],[4],[2]]
    | 42 => [[32],[16,10],[8],[4],[2]]
    | 44 => [[32],[16,12],[8],[4],[2]]
    | 46 | 47 | 49 | 50 | 52 => [[32,n-32],[16],[8],[4],[2]]
    | _ => [[32],[16],[8],[4,3],[2]])

private theorem six_checked (n : Fin 65) (pos : 0 < n.val) (other : 64-n.val ∉ upperTiers) :
    (sixSchedule n).length = 6 ∧ ((replay true (sixSchedule n)).any fun (w,stock) =>
      64 ∈ stock && n.val ∈ stock && w ≤ 8) = true := by
  revert n
  decide +kernel

private theorem small_offset (hd : d ∈ [1,2,3,5]) (hr : 3 ≤ r) : PairAt true r d (r+1) := by
  induction hr with
  | refl =>
    by_cases five : d = 5
    · subst d
      have run := replay_sound (show replay true [[8,5],[4],[2]] = some (4,[8,5,4,2,1]) by decide)
      exact ⟨_,_,run,by decide,by decide,by decide⟩
    · have run := replay_sound (show replay true [[8],[4,3],[2]] = some (4,[8,4,3,2,1]) by decide)
      exact ⟨_,_,run,by decide,by simp_all <;> omega,by decide⟩
  | step _ ih => exact extend_low ih

theorem outside_pair (hk : 6 ≤ k) (pos : 0 < n) (hi : n ≤ 2^k) (other : 2^k-n ∉ upperTiers) :
    PairAt true k n (2*k-4) := by
  induction k generalizing n with
  | zero => omega
  | succ r ih =>
    by_cases base : r = 5
    · subst r
      obtain ⟨len,h⟩ := six_checked ⟨n,by change n ≤ 64 at hi; omega⟩ pos other
      cases eq : replay true (sixSchedule n) with
      | none => simp [eq] at h
      | some result =>
        obtain ⟨w,stock⟩ := result
        simp [eq] at h
        have run := replay_sound eq
        rw [len] at run
        exact ⟨_,_,run,h.1.1,h.1.2,h.2⟩
    · have hr : 6 ≤ r := by omega
      rw [Nat.pow_succ] at hi other
      by_cases low : n ≤ 2^r
      · by_cases near : 2^r-n ∈ [1,2,3,5]
        · obtain ⟨w,stock,run,top,small,cost⟩ := small_offset near (by omega : 3 ≤ r)
          have sub : Gate true stock n := by
            have eq : 2^r-(2^r-n) = n := by omega
            exact eq ▸ Gate.sub rfl top small (by omega)
          have step := Run.step run [2^r+2^r,n] (by
            intro v hv
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
            rcases hv with h|h <;> subst v
            · exact .add top top
            · exact sub) (by simp)
          exact ⟨_,_,step,by simp [Nat.pow_succ]; omega,by simp,by simp; omega⟩
        · have prev := sharp_pair (by omega : 4 ≤ r) pos low
          have h : discount (2^r-n) = 3 := by simp_all [discount]
          rw [h] at prev
          exact pair_mono (extend_low prev) (by omega)
      · have eq : 2^r-(n-2^r) = 2^r*2-n := by omega
        have prev := ih hr (n := n-2^r) (by omega) (by omega) (eq ▸ other)
        have next := extend_high prev
        rw [show 2^r+(n-2^r) = n by omega] at next
        exact pair_mono next (by omega)

theorem pure_seventeen_upper (hk : 6 ≤ k) : Feasible false 2 k (2*k-3) (2^k-17) := by
  have run := replay_sound (show replay false [[64,47],[32],[16,15],[8,7],[4,3],[2]] =
    some (10,[64,47,32,16,15,8,7,4,3,2,1]) by decide)
  have seed : PairAt false 6 (2^6-17) 10 := ⟨_,_,run,by decide,by decide,by decide⟩
  have pair := propagate seed (by decide) hk
  cases k with
  | zero => omega
  | succ r =>
    have cap : 64 ≤ 2^(r+1) := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have sol := trim pair (by omega)
    rwa [show 10+2*(r+1-6)-1 = 2*(r+1)-3 by omega] at sol

theorem pure_forty_seven_upper : Feasible false 2 6 8 47 := by
  have run := replay_sound (show replay false [[47],[21,26],[13],[8,5],[4],[2]] =
    some (8,[47,21,26,13,8,5,4,2,1]) by decide)
  exact ⟨_,_,run,by decide,by decide⟩

end Chains
