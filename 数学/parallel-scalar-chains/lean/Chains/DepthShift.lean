import Chains.Model

namespace Chains.DepthShift

private def Covers (limit depth : Nat) (stock : List Nat) (otherDepth : Nat) (other : List Nat) :=
  ∀ d ≤ limit, 2^depth-d ∈ stock → 2^otherDepth-d ∈ other

private def Copy (s : Bool) (width limit depth : Nat) (stock : List Nat)
    (otherDepth charge budget : Nat) :=
  ∃ paid other, Run s width otherDepth paid other ∧ Covers limit depth stock otherDepth other ∧
    paid + charge ≤ budget

private theorem fresh (prior : Run s width r work stock) (large : d < 2^r)
    (hit : 2^(r+1)-d ∈ batch ++ stock) : 2^(r+1)-d ∈ batch := by
  apply (List.mem_append.mp hit).resolve_right
  intro mem
  have bound := (bounds prior mem).2
  rw [Nat.pow_succ] at bound
  omega

private theorem extend_copy (prior : Run s width r work stock) (batch : List Nat)
    (legal : ∀ value ∈ batch, Gate s stock value) (fits : batch.length ≤ width)
    (high : limit < 2^r) (enough : limit ≤ 2^otherDepth)
    (copy : Copy s width limit r stock otherDepth charge budget) :
    Copy s width limit (r+1) (batch ++ stock) (otherDepth+1) charge (budget+batch.length) := by
  obtain ⟨paid,other,run,kept,cost⟩ := copy
  let values := batch.filter fun v => decide (2^(r+1)-limit ≤ v)
  let translate := fun v => 2^(otherDepth+1)-(2^(r+1)-v)
  let next := values.map translate
  have len : next.length ≤ batch.length := by
    simpa [next,values] using List.length_filter_le (fun v => decide (2^(r+1)-limit ≤ v)) batch
  have gates (v : Nat) (mem : v ∈ next) : Gate s other v := by
    obtain ⟨old,present,rfl⟩ := List.mem_map.mp mem
    obtain ⟨inBatch,lo⟩ := List.mem_filter.mp present
    have low : 2^(r+1)-limit ≤ old := of_decide_eq_true lo
    have upper := (bounds (.step prior batch legal fits) (List.mem_append_left _ inBatch)).2
    let deficit := 2^(r+1)-old
    have small : deficit ≤ limit := by dsimp [deficit]; omega
    have gate : Gate s stock (2^(r+1)-deficit) := by
      rw [show 2^(r+1)-deficit = old by dsimp [deficit]; omega]
      exact legal old inBatch
    obtain ⟨part,ordered,left,right⟩ := deficit_parents prior (by omega : deficit < 2^r) gate
    have lhs := kept part.val (by omega) left
    have rhs := kept (deficit-part.val) (by omega) right
    have eq : translate old = (2^otherDepth-part.val)+(2^otherDepth-(deficit-part.val)) := by
      change 2^(otherDepth+1)-deficit = _
      rw [Nat.pow_succ]; omega
    exact eq ▸ Gate.add lhs rhs
  refine ⟨_,_,.step run next gates (by omega),?_,by omega⟩
  intro deficit small hit
  have member := fresh prior (by omega : deficit < 2^r) hit
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨2^(r+1)-deficit,List.mem_filter.mpr ⟨member,decide_eq_true (by omega)⟩,?_⟩
  dsimp [translate]; rw [Nat.pow_succ (n := 2) (m := r)]; omega

private def Shiftable (s : Bool) (width limit base depth work : Nat) (stock : List Nat) :=
  base < depth ∧ Copy s width limit depth stock (depth-1) 2 work ∧
    Copy s width limit depth stock (depth+1) 0 (work+2)

private theorem lift_shift (prior : Run s width r work stock) (batch : List Nat)
    (legal : ∀ value ∈ batch, Gate s stock value) (fits : batch.length ≤ width)
    (cap : limit < 2^base) (move : Shiftable s width limit base r work stock) :
    Shiftable s width limit base (r+1) (work+batch.length) (batch++stock) := by
  obtain ⟨above,shorter,longer⟩ := move
  have high : limit < 2^r := Nat.lt_of_lt_of_le cap (Nat.pow_le_pow_right (by decide) (by omega))
  have lo : limit ≤ 2^(r-1) := Nat.le_trans (Nat.le_of_lt cap) (Nat.pow_le_pow_right (by decide) (by omega))
  have hi : limit ≤ 2^(r+1) := Nat.le_trans (Nat.le_of_lt cap) (Nat.pow_le_pow_right (by decide) (by omega))
  have lower := extend_copy prior batch legal fits high lo shorter
  have upper := extend_copy prior batch legal fits high hi longer
  refine ⟨by omega,?_,?_⟩
  · simpa only [show r-1+1 = r by omega, Nat.add_one_sub_one] using lower
  · simpa only [show work+2+batch.length = work+batch.length+2 by omega] using upper

private theorem only_two {batch : List Nat} (hx : x ∈ batch) (hy : y ∈ batch) (ne : x ≠ y)
    (small : batch.length ≤ 2) (hz : z ∈ batch) : z = x ∨ z = y := by
  cases batch with
  | nil => simp at hx
  | cons head tail =>
    cases tail with
    | nil => simp_all
    | cons second rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using small)
      subst rest
      simp_all <;> grind

private theorem shift_pair (prior : Run s width r work stock) (batch : List Nat)
    (legal : ∀ value ∈ batch, Gate s stock value) (fits : batch.length ≤ width)
    (above : base ≤ r) (cap : limit < 2^r) (pos : 0 < t) (within : t ≤ limit)
    (top : 2^(r+1) ∈ batch) (hit : 2^(r+1)-t ∈ batch)
    (oldTop : 2^r ∈ stock) (oldHit : 2^r-t ∈ stock) (small : batch.length ≤ 2) :
    Shiftable s width limit base (r+1) (work+batch.length) (batch++stock) := by
  have cap' : limit < 2^(r+1) := by rw [Nat.pow_succ]; omega
  have distinct : 2^(r+1) ≠ 2^(r+1)-t := by omega
  have two := distinct_cost top hit distinct
  have casesD (d : Nat) (le : d ≤ limit) (mem : 2^(r+1)-d ∈ batch++stock) : d = 0 ∨ d = t := by
    have h := only_two top hit distinct small (fresh prior (by omega) mem)
    omega
  have run := Run.step prior batch legal fits
  refine ⟨by omega,⟨_,_,prior,?_,by omega⟩,?_⟩
  · intro d le mem
    rcases casesD d le mem with rfl|rfl
    · simpa using oldTop
    · simpa using oldHit
  · let next := [2^(r+1)+2^(r+1), 2^(r+1)+(2^(r+1)-t)]
    have ok (v : Nat) (mem : v ∈ next) : Gate s (batch++stock) v := by
      simp only [next,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with h|h <;> subst v
      · exact .add (List.mem_append_left _ top) (List.mem_append_left _ top)
      · exact .add (List.mem_append_left _ top) (List.mem_append_left _ hit)
    have ext := Run.step run next ok (by change 2 ≤ width; omega)
    refine ⟨_,_,ext,?_,by simp [next]⟩
    intro d le mem
    apply List.mem_append_left
    rcases casesD d le mem with h|h <;> subst d <;>
      simp only [next,List.mem_cons,List.not_mem_nil,or_false,Nat.sub_zero,Nat.pow_succ 2 (r+1)] <;> omega

private theorem shift_or_bound (run : Run s width k work stock) (cap : limit < 2^base)
    (pos : 0 < t) (within : t ≤ limit) (bits : t < 2^digits) (marked : Bool)
    (top : marked = true → 2^k ∈ stock) (hit : 2^k-t ∈ stock) :
    Shiftable s width limit base k work stock ∨
      3*(k-base) ≤ work + 2*digits + (if marked then 0 else 2) := by
  induction run generalizing t digits marked with
  | start => exact Or.inr (by simp)
  | @step r paid old prior batch legal fits ih =>
    by_cases above : base ≤ r
    case neg => exact Or.inr (by omega)
    by_cases moved : Shiftable s width limit base (r+1) (paid+batch.length) (batch++old)
    case pos => exact Or.inl moved
    right
    have noEarlier : ¬ Shiftable s width limit base r paid old := fun h =>
      moved (lift_shift prior batch legal fits cap h)
    have high : limit < 2^r := Nat.lt_of_lt_of_le cap (Nat.pow_le_pow_right (by decide) above)
    have newHit := fresh prior (by omega : t < 2^r) hit
    have one := List.length_pos_of_mem newHit
    have newTop (h : 2^(r+1) ∈ batch++old) : 2^(r+1) ∈ batch := by
      simpa only [Nat.sub_zero] using fresh prior (d := 0) (Nat.two_pow_pos r) (by simpa using h)
    obtain ⟨part,ordered,left,right⟩ := deficit_parents prior (by omega : t < 2^r) (legal _ newHit)
    by_cases zero : part.val = 0
    · simp only [zero,Nat.sub_zero] at left right
      have lower := (ih pos within bits true (fun _ => left) right).resolve_left noEarlier
      cases marked with
      | false => simp at lower ⊢; omega
      | true =>
        have three : 3 ≤ batch.length := by
          apply Classical.byContradiction
          intro narrow
          exact moved (shift_pair prior batch legal fits above high pos within (newTop (top rfl)) newHit
            left right (by omega))
        simp at lower ⊢; omega
    · have oldTop (present : marked = true) : 2^r ∈ old := by
        have gate : Gate s old (2^(r+1)-0) := legal _ (newTop (top present))
        obtain ⟨u,_,mem,_⟩ := deficit_parents prior (Nat.two_pow_pos r) gate
        have val := u.isLt
        simpa only [show u.val = 0 by omega,Nat.sub_zero] using mem
      cases digits with
      | zero => simp at bits; omega
      | succ digits =>
        rw [Nat.pow_succ] at bits
        have lower := (ih (by omega : 0 < part.val) (by omega) (by omega : part.val < 2^digits)
          marked oldTop left).resolve_left noEarlier
        omega

theorem shift_cheap (run : Run s width k work stock) (pos : 0 < d) (cap : d < 2^base)
    (large : 5*base+1 ≤ k) (budget : work ≤ 2*k-2) (hit : 2^k-d ∈ stock) :
    (∃ paid other, Run s width (k-1) paid other ∧ 2^(k-1)-d ∈ other ∧ paid+2 ≤ work) ∧
    Feasible s width (k+1) (work+2) (2^(k+1)-d) := by
  have result := shift_or_bound run cap pos (Nat.le_refl d) cap false (by simp) hit
  have moved := result.resolve_right (by simp; omega)
  obtain ⟨_,⟨costA,older,shorter,keepsA,leA⟩,⟨costB,newer,longer,keepsB,leB⟩⟩ := moved
  exact ⟨⟨costA,older,shorter,keepsA d (Nat.le_refl _) hit,leA⟩,
    ⟨costB,newer,longer,keepsB d (Nat.le_refl _) hit,by omega⟩⟩

end Chains.DepthShift
