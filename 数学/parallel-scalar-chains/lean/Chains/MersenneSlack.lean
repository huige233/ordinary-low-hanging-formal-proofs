import Chains.Upper

namespace Chains.MersenneSlack

private theorem double_keep (run : Run false 2 depth cost stock) (source : value ∈ stock)
    (count : Nat) : ∃ next, Run false 2 (depth+count) (cost+count) next ∧
      2^count*value ∈ next ∧ ∀ other ∈ stock, other ∈ next := by
  induction count with
  | zero => exact ⟨stock,run,by simpa using source,fun _ mem => mem⟩
  | succ count ih =>
    obtain ⟨old,prior,hit,kept⟩ := ih
    have trace := Run.step prior [2^count*value+2^count*value]
      (by simpa using Gate.add (signed := false) hit hit) (by simp)
    refine ⟨_,trace,?_,fun other mem => List.mem_append_right _ (kept other mem)⟩
    simp only [Nat.pow_succ,Nat.mul_two,Nat.add_mul,List.mem_append,List.mem_singleton,
      true_or]

private theorem accumulate (run : Run false 2 depth cost stock) (high : value ∈ stock)
    (low : total ∈ stock) (count : Nat) :
    ∃ next, Run false 2 (depth+(count+1)) (cost+(count+1)+1) next ∧
      2^(count+1)*value ∈ next ∧ value+total ∈ next := by
  have batch := Run.step run [value+value,value+total] (by
    intro item mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact .add high high
    · exact .add high low) (by simp)
  obtain ⟨next,trace,hit,keep⟩ := double_keep batch (value := value+value) (by simp) count
  refine ⟨next,?_,?_,keep _ (by simp)⟩
  · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using trace
  · simpa [Nat.pow_succ,Nat.mul_assoc,Nat.two_mul,Nat.mul_add] using hit

private theorem join_blocks (p : Nat) (positive : 0 < m) (h : block+1 = 2^m)
    (run : Run false 2 depth cost stock) (mem : block ∈ stock) :
    ∃ next, Run false 2 (depth+(p+1)*m) (cost+(p+1)*m+p) next ∧
      2^((p+1)*m)*block ∈ next ∧ 2^((p+1)*m)-1 ∈ next := by
  induction p with
  | zero =>
    obtain ⟨next,trace,hit,keep⟩ := double_keep run mem m
    exact ⟨next,by simpa using trace,by simpa using hit,by simpa [← h] using keep block mem⟩
  | succ p ih =>
    obtain ⟨old,prior,high,low⟩ := ih
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
    obtain ⟨next,trace,hit,keep⟩ := accumulate prior high low r
    have power : 2^((p+1+1)*(r+1)) = 2^((p+1)*(r+1))*2^(r+1) := by
      rw [Nat.succ_mul,Nat.pow_add]
    refine ⟨next,?_,?_,?_⟩
    · simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using trace
    · rw [power]
      rw [Nat.mul_comm (2^((p+1)*(r+1))) (2^(r+1)),Nat.mul_assoc]
      exact hit
    · rw [power,← h,Nat.mul_add,Nat.mul_one]
      have pos := Nat.two_pow_pos ((p+1)*(r+1))
      rwa [show 2^((p+1)*(r+1))*block + 2^((p+1)*(r+1))-1 =
        2^((p+1)*(r+1))*block + (2^((p+1)*(r+1))-1) by omega]

theorem one_extra_round (hm : 2 ≤ m) (hq : 2 ≤ q) :
    Feasible false 2 (q*m+1) (q*m+m+q-3) (2^(q*m)-1) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hq
  have pos : 1 < 2^m := Nat.one_lt_two_pow (by omega)
  obtain ⟨cost,stock,run,hit,bound⟩ := pure_upper hm (n := 2^m-1) (by omega) (by omega)
  obtain ⟨old,prior,high,low⟩ := join_blocks p (by omega : 0 < m)
    (block := 2^m-1) (by omega) run hit
  let upper := 2^((p+1)*m)
  have pos' : 0 < upper := Nat.two_pow_pos _
  have exponent : (2+p)*m = (p+1)*m+m := by rw [show 2+p = (p+1)+1 by omega,Nat.succ_mul]
  have cap : 2^((2+p)*m) = upper*2^m := by rw [exponent,Nat.pow_add]
  have sum : upper*(2^m-1)+(upper-1) = 2^((2+p)*m)-1 := by
    rw [cap,show upper*2^m = upper*((2^m-1)+1) by congr 1; omega,Nat.mul_add,Nat.mul_one]
    omega
  have last := Run.step prior [upper*(2^m-1)+(upper-1)] (by simpa using Gate.add high low) (by simp)
  have clock : (2+p)*m+1 = m+(p+1)*m+1 := by omega
  rw [clock]
  refine ⟨_,_,last,List.mem_append_left old (List.mem_singleton.mpr sum.symm),?_⟩
  simp only [List.length_cons,List.length_nil]
  omega

private theorem shortest_upper_aux (index : Nat) :
    ∃ stock, Run false 1 (2^index-1+index) (2^index-1+index) stock ∧
      2^(2^index)-1 ∈ stock := by
  have extend {depth cost : Nat} {stock : List Nat} (prior : Run false 1 depth cost stock)
      {value : Nat} (mem : value ∈ stock) (count : Nat) :
      ∃ old, Run false 1 (depth+count) (cost+count) old ∧ 2^count*value ∈ old ∧ value ∈ old := by
    induction count with
    | zero => exact ⟨_,prior,by simpa using mem,mem⟩
    | succ count ih =>
      obtain ⟨old,trace,high,low⟩ := ih
      have next := Run.step trace [2^count*value+2^count*value]
        (by simpa using Gate.add (signed := false) high high) (by simp)
      refine ⟨_,next,?_,List.mem_append_right _ low⟩
      simp only [Nat.pow_succ,Nat.mul_two,Nat.add_mul,List.mem_append,List.mem_singleton,true_or]
  induction index with
  | zero => exact ⟨_,.start,by decide⟩
  | succ index ih =>
    obtain ⟨stock,prior,low⟩ := ih
    let exponent := 2^index
    let cap := 2^exponent
    obtain ⟨old,trace,high,keep⟩ := extend prior low exponent
    have next := Run.step trace [cap*(cap-1)+(cap-1)] (by simpa using Gate.add high keep) (by simp)
    have pos : 0 < exponent := Nat.two_pow_pos _
    have capPos : 0 < cap := Nat.two_pow_pos _
    have square : 2^(2^(index+1)) = cap*cap := by rw [Nat.pow_succ,Nat.mul_two,Nat.pow_add]
    have prod : cap*cap = cap*(cap-1)+cap := by
      calc cap*cap = cap*((cap-1)+1) := by congr 1; omega
           _ = _ := by rw [Nat.mul_add,Nat.mul_one]
    have clock : 2^(index+1)-1+(index+1) = (2^index-1+index)+exponent+1 := by
      change _ = (exponent-1+index)+exponent+1
      rw [Nat.pow_succ]
      change exponent*2-1+(index+1) = _
      omega
    rw [clock,square]
    refine ⟨_,next,List.mem_append_left old (List.mem_singleton.mpr ?_)⟩
    omega

theorem sequential_upper (index : Nat) :
    Feasible false 1 (2^index-1+index) (2^index-1+index) (2^(2^index)-1) := by
  obtain ⟨stock,run,hit⟩ := shortest_upper_aux index
  exact ⟨_,stock,run,hit,Nat.le_refl _⟩

inductive Flow : Nat → Nat → Nat → List Nat → List Nat → Prop where
  | start : Flow 0 0 0 [] [0,1]
  | step (prior : Flow depth earlier last stock front) (batch : List Nat)
      (nonempty : 0 < batch.length)
      (legal : ∀ value ∈ batch, ∃ left ∈ front++stock, ∃ right ∈ front++stock, value=left+right) :
      Flow (depth+1) (earlier+last) (batch.length-1) (front++stock) batch

private theorem cap_flow (flow : Flow depth earlier last stock front) (mem : value ∈ front++stock) :
    value ≤ 2^depth := by
  induction flow generalizing value with
  | start => simp_all; omega
  | @step depth earlier last stock front prior batch _ legal ih =>
    rw [Nat.pow_succ]
    rcases List.mem_append.mp mem with fresh|old
    · obtain ⟨left,hl,right,hr,rfl⟩ := legal _ fresh
      have := ih hl; have := ih hr; omega
    · have := ih old; omega

private theorem old_cap (flow : Flow (r+1) earlier last stock front) (mem : value ∈ stock) :
    value ≤ 2^r := by cases flow with | step prior _ _ _ => exact cap_flow prior mem

private theorem width_last (flow : Flow (r+1) earlier last stock front) :
    front.length ≤ last+1 := by cases flow with | step => omega

theorem transfer_gap (flow : Flow depth earlier last stock front)
    (member : value ∈ front++stock) (proper : value < 2^depth) :
    2^(depth-(earlier+2)) ≤ 2^depth-value := by
  induction flow generalizing value with
  | start => simp_all
  | @step depth earlier last stock front prior batch _ legal ih =>
    by_cases small : depth+1 ≤ earlier+last+2
    · rw [Nat.sub_eq_zero_of_le small]; simp; omega
    have mono {left right : Nat} (hle : left ≤ right) : 2^left ≤ 2^right :=
      Nat.pow_le_pow_right (by decide) hle
    have prevCap := fun v (mem : v ∈ front++stock) => cap_flow prior mem
    rcases List.mem_append.mp member with fresh|old
    · obtain ⟨left,hl,right,hr,rfl⟩ := legal _ fresh
      have cl := prevCap left hl
      have cr := prevCap right hr
      rw [Nat.pow_succ] at proper ⊢
      have slack := mono (show depth+1-(earlier+last+2) ≤ depth-(earlier+2)+1 by omega)
      rw [Nat.pow_succ] at slack
      by_cases eq : left = right
      · subst right
        have gap := ih hl (by omega)
        omega
      by_cases crowded : 0 < last
      · have slack' := mono (show depth+1-(earlier+last+2) ≤ depth-(earlier+2) by omega)
        by_cases below : left < 2^depth
        · have := ih hl below; omega
        · have := ih hr (by omega); omega
      · cases depth with
        | zero => omega
        | succ r =>
          have bound := width_last prior
          have split : left ∈ stock ∨ right ∈ stock := by
            rcases List.mem_append.mp hl with hf|hs
            · rcases List.mem_append.mp hr with hg|hs
              · have := distinct_cost hf hg eq; omega
              · exact Or.inr hs
            · exact Or.inl hs
          have offset := mono (show r+1+1-(earlier+last+2) ≤ r by omega)
          rw [Nat.pow_succ] at cl cr ⊢
          rcases split with smallLeft|smallRight
          · have := old_cap prior smallLeft; omega
          · have := old_cap prior smallRight; omega
    · have cap := prevCap value old
      have limit := mono (show depth+1-(earlier+last+2) ≤ depth by omega)
      rw [Nat.pow_succ]
      omega

inductive Tree where | leaf | fork (left right : Tree)

def shortLeaves : Nat → Tree → Nat
  | _, .leaf => 1
  | 0, .fork _ _ => 0
  | depth+1, .fork left right => shortLeaves depth left + shortLeaves depth right

theorem short_leaf_bound (tree : Tree) (depth : Nat) : shortLeaves depth tree ≤ 2^depth := by
  induction depth generalizing tree with
  | zero => cases tree <;> simp [shortLeaves]
  | succ depth ih =>
    cases tree with
    | leaf => exact Nat.two_pow_pos _
    | fork left right =>
      have := ih left
      have := ih right
      simp only [shortLeaves,Nat.pow_succ]; omega

private theorem linear_pow (count : Nat) : count+1 ≤ 2^count := by
  induction count with
  | zero => decide
  | succ count ih => rw [Nat.pow_succ]; omega

def patterns : List Nat → Nat
  | [] => 1
  | head :: rest => (head+1)*patterns rest

theorem group_patterns (sizes : List Nat) :
    patterns sizes ≤ 2^(sizes.sum/32+5*sizes.length) := by
  induction sizes with
  | nil => decide
  | cons head rest ih =>
    have one : head+1 ≤ 2^(head/32+5) := by
      rw [Nat.pow_add]
      have := linear_pow (head/32)
      omega
    have combined := Nat.mul_le_mul one ih
    rw [← Nat.pow_add] at combined
    apply Nat.le_trans combined
    apply Nat.pow_le_pow_right (by decide)
    simp only [List.length_cons,List.sum_cons]
    omega

private theorem linear_majorant (large : 16 ≤ exponent) : 108*exponent+129 ≤ 2^exponent := by
  obtain ⟨diff,rfl⟩ := Nat.exists_eq_add_of_le large
  induction diff with
  | zero => decide
  | succ diff ih =>
    change 108*(16+diff+1)+129 ≤ 2^(16+diff+1)
    rw [Nat.pow_succ]
    have h := ih (by omega)
    omega

theorem depth_work_obstruction (hs : 2^40 ≤ s) (he : surplus ≤ s)
    (irregular short exceptional : Nat) (groups : List Nat)
    (hm : irregular ≤ 3*surplus+5) (hb : groups.sum ≤ 3*irregular+1)
    (ht : short ≤ 9*irregular+2) (hx : exceptional ≤ surplus/32+2^35)
    (hg : groups.length ≤ exceptional+1)
    (support : 2^s ≤ (short+1)*patterns groups) : False := by
  have growth := linear_majorant (exponent := s/4) (by omega)
  have shortBound : short+1 ≤ 2^(s/4) := by omega
  have bound := Nat.le_trans support (Nat.mul_le_mul shortBound (group_patterns groups))
  rw [← Nat.pow_add] at bound
  have strict : s/4+(groups.sum/32+5*groups.length) < s := by omega
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) strict
  omega

theorem growing_slack_obstruction {roundSlack exponent surplus marked exceptions : Nat}
    (groups : List Nat) (he : surplus ≤ exponent)
    (hm : marked ≤ 3*surplus+6*roundSlack+1) (hb : groups.sum ≤ 3*marked+1)
    (hx : exceptions ≤ surplus/32+(roundSlack+1)*2^34) (hg : groups.length ≤ exceptions+1)
    (large : 2^40*(roundSlack+1) ≤ exponent)
    (support : 2^exponent ≤ (marked+(roundSlack+1)*(3*marked+1)+1)*patterns groups) : False := by
  have hm' : marked ≤ 4*exponent := by omega
  have linear := linear_majorant (exponent := exponent/16) (by omega)
  have power : 4*exponent+2 ≤ 2^(exponent/16) := by omega
  have coef : marked+(roundSlack+1)*(3*marked+1)+1 ≤ (4*exponent+2)*(12*exponent+5) := by
    have bound := Nat.mul_le_mul (show roundSlack+1 ≤ 4*exponent+2 by omega)
      (show 3*marked+1 ≤ 12*exponent+2 by omega)
    rw [show 12*exponent+5 = (12*exponent+2)+3 by omega,
      Nat.mul_add (4*exponent+2) (12*exponent+2) 3]
    omega
  have power' : 12*exponent+5 ≤ 2^(exponent/16+1) := by rw [Nat.pow_succ]; omega
  have coeffPow := Nat.le_trans coef (Nat.mul_le_mul power power')
  rw [← Nat.pow_add] at coeffPow
  have combined := Nat.le_trans support (Nat.mul_le_mul coeffPow (group_patterns groups))
  rw [← Nat.pow_add] at combined
  have strict : exponent/16+(exponent/16+1)+(groups.sum/32+5*groups.length) < exponent := by omega
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) strict
  omega

end Chains.MersenneSlack
