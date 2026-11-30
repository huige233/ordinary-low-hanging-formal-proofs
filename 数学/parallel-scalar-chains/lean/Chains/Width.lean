import Chains.Eventual

namespace Chains.Width

private theorem gate_inputs (gate : Gate s stock value) :
    ∃ left ∈ stock, ∃ right ∈ stock, ∀ other : List Nat,
      left ∈ other → right ∈ other → Gate s other value := by
  cases gate with
  | add left right => exact ⟨_,left,_,right,fun _ a b => .add a b⟩
  | sub sign left right order => exact ⟨_,left,_,right,fun _ a b => .sub sign a b order⟩

private theorem gate_mono (gate : Gate s stock value) (covers : stock ⊆ other) : Gate s other value := by
  obtain ⟨_,left,_,right,build⟩ := gate_inputs gate
  exact build _ (covers left) (covers right)

private theorem batch_inputs {batch stock : List Nat} (legal : ∀ v ∈ batch, Gate s stock v) :
    ∃ needs : List Nat, needs.length ≤ 2*batch.length ∧ needs ⊆ stock ∧
      ∀ other : List Nat, needs ⊆ other → ∀ v ∈ batch, Gate s other v := by
  induction batch with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons head tail ih =>
    obtain ⟨left,hl,right,hr,build⟩ := gate_inputs (legal head (by simp))
    obtain ⟨needs,len,sub,rest⟩ := ih (fun v hv => legal v (by simp [hv]))
    refine ⟨left :: right :: needs,by simp; omega,?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|more
      · exact hl
      rcases List.mem_cons.mp more with rfl|mem
      · exact hr
      · exact sub mem
    · intro other cover v hv
      rcases List.mem_cons.mp hv with rfl|mem
      · exact build _ (cover (by simp)) (cover (by simp))
      · exact rest _ (fun _ h => cover (by simp [h])) _ mem

private theorem prioritize (needs batch : List Nat) :
    ∃ front back : List Nat, batch.Perm (front ++ back) ∧ front.length ≤ needs.length ∧
      ∀ v ∈ needs, v ∈ batch → v ∈ front := by
  induction needs generalizing batch with
  | nil => exact ⟨[],batch,by simp,by simp,by simp⟩
  | cons head tail ih =>
    by_cases present : head ∈ batch
    · obtain ⟨front,back,perm,len,keep⟩ := ih (batch.erase head)
      refine ⟨head :: front,back,(List.perm_cons_erase present).trans (perm.cons head),by simpa,?_⟩
      intro v hv hb
      by_cases eq : v = head
      · simp [eq]
      · exact List.mem_cons_of_mem _ (keep v ((List.mem_cons.mp hv).resolve_left eq)
          ((List.mem_erase_of_ne eq).mpr hb))
    · obtain ⟨front,back,perm,len,keep⟩ := ih batch
      refine ⟨front,back,perm,by simp; omega,?_⟩
      intro v hv hb
      rcases List.mem_cons.mp hv with rfl|mem
      · contradiction
      · exact keep v mem hb

private theorem redistribute (prior : Run s cap r paid old) (peak tail : List Nat)
    (makePeak : ∀ v ∈ peak, Gate s old v) (makeTail : ∀ v ∈ tail, Gate s (peak ++ old) v)
    (wide : cap < peak.length) (inputsFit : 2*tail.length ≤ cap) (room : peak.length+tail.length ≤ 2*cap) :
    ∃ other, Run s cap (r+2) (paid+peak.length+tail.length) other ∧ tail ++ (peak ++ old) ⊆ other := by
  obtain ⟨needs,len,fromStock,rebuild⟩ := batch_inputs makeTail
  obtain ⟨front,back,perm,short,kept⟩ := prioritize needs peak
  let extra := cap-front.length
  let early := front ++ back.take extra
  let late := back.drop extra
  have split : peak.Perm (early ++ late) := by simpa [early,late,List.append_assoc] using perm
  have totals := perm.length_eq
  simp only [List.length_append] at totals
  have earlyLen : early.length = cap := by simp [early,extra]; omega
  have lengthSum := split.length_eq
  simp only [List.length_append,earlyLen] at lengthSum
  have keep : needs ⊆ early ++ old := by
    intro v mem
    rcases List.mem_append.mp (fromStock mem) with hit|hit
    · exact List.mem_append_left _ (List.mem_append_left _ (kept _ mem hit))
    · exact List.mem_append_right _ hit
  have next := Run.step prior early (fun v h => makePeak v (split.mem_iff.mpr (List.mem_append_left _ h))) (by omega)
  have finish := Run.step next (tail ++ late) (by
    intro v hv
    rcases List.mem_append.mp hv with mem|mem
    · exact rebuild _ keep _ mem
    · exact gate_mono (makePeak v (split.mem_iff.mpr (List.mem_append_right _ mem))) (List.subset_append_right ..))
    (by simp; omega)
  refine ⟨(tail ++ late) ++ (early ++ old),?_,?_⟩
  · have same : paid+early.length+(tail ++ late).length = paid+peak.length+tail.length := by
      rw [List.length_append (as := tail) (bs := late)]; omega
    exact same ▸ finish
  · intro v hv
    simp only [List.mem_append] at hv ⊢
    rcases hv with mem|(mem|mem)
    · exact Or.inl (Or.inl mem)
    · rcases List.mem_append.mp (split.mem_iff.mp mem) with mem|mem
      · exact Or.inr (Or.inl mem)
      · exact Or.inl (Or.inr mem)
    · exact Or.inr (Or.inr mem)

private inductive Packed (s : Bool) (cap : Nat) : Nat → Nat → List Nat → Prop where
  | fits (run : Run s cap k work other) (cover : stock ⊆ other) : Packed s cap k work stock
  | spill (run : Run s cap r paid old) (spent : r ≤ paid) (peak : List Nat) (wide : cap < peak.length)
      (legal : ∀ v ∈ peak, Gate s old v) (cover : stock ⊆ peak ++ old) :
      Packed s cap (r+1) (paid+peak.length) stock

private theorem pack (run : Run s width k work stock) (high : ∃ n ∈ stock, 2^k < 2*n)
    (budget : 2*(work+1) ≤ 2*k+3*cap) : k ≤ work ∧ Packed s cap k work stock := by
  induction run with
  | start => exact ⟨by decide,.fits .start (fun _ h => h)⟩
  | @step r paid old prior batch legal fits ih =>
    obtain ⟨target,mem,large⟩ := high
    rw [Nat.pow_succ] at large
    have fresh : target ∈ batch := (List.mem_append.mp mem).resolve_right (fun h => by
      have := (bounds prior h).2; omega)
    have nonempty := List.length_pos_of_mem fresh
    obtain ⟨left,hl,right,hr,eq⟩ := high_parents prior (by omega) (legal _ fresh)
    have earlier : ∃ n ∈ old, 2^r < 2*n := by
      by_cases upper : 2^r < 2*left
      · exact ⟨left,hl,upper⟩
      · exact ⟨right,hr,by omega⟩
    obtain ⟨spent,packed⟩ := ih earlier (by omega)
    refine ⟨by omega,?_⟩
    cases packed with
    | fits earlierRun cover =>
      have mapped := fun v hv => gate_mono (legal v hv) cover
      have includes : batch ++ old ⊆ batch ++ _ := List.append_subset.mpr
        ⟨List.subset_append_left ..,List.subset_append_of_subset_right _ cover⟩
      by_cases narrow : batch.length ≤ cap
      · exact .fits (.step earlierRun batch mapped narrow) includes
      · exact .spill earlierRun spent batch (by omega) mapped includes
    | spill earlierRun prefixCost peak wide makePeak cover =>
      obtain ⟨_,both,all⟩ := redistribute earlierRun peak batch makePeak (fun v hv => gate_mono (legal v hv) cover)
        wide (by omega) (by omega)
      exact .fits both ((List.append_subset.mpr ⟨List.subset_append_left ..,
        List.subset_append_of_subset_right _ cover⟩).trans all)

theorem fit_of_surplus (run : Run s width k work stock) (hit : n ∈ stock) (high : 2^k < 2*n)
    (budget : 2*(work+1) ≤ 2*k+3*cap) : Feasible s cap k work n := by
  obtain ⟨spent,packed⟩ := pack run ⟨n,hit,high⟩ budget
  cases packed with
  | fits other cover => exact ⟨_,_,other,cover hit,Nat.le_refl _⟩
  | spill prior prefixCost peak wide legal cover =>
    rcases List.mem_append.mp (cover hit) with mem|mem
    · exact ⟨_,_,.step prior [n] (by simpa using legal _ mem) (by simp; omega),by simp,by simp; omega⟩
    · exact ⟨_,_,.step prior [] (by simp) (by simp),by simpa using mem,by simp⟩

def Matches (s : Bool) (cap k n : Nat) :=
  ∃ cost, LeastWork s none k n cost ∧ LeastWork s (some cap) k n cost

theorem optimal_at_width (opt : LeastWork s none k n cost) (high : 2^k < 2*n)
    (budget : 2*(cost+1) ≤ 2*k+3*cap) : LeastWork s (some cap) k n cost := by
  obtain ⟨_,_,_,run,member⟩ := opt.1
  obtain ⟨paid,stock,short,hit,cheap⟩ := fit_of_surplus run member high budget
  have eq := Nat.le_antisymm cheap (opt.2 _ ⟨cap,stock,trivial,short,hit⟩)
  refine ⟨eq ▸ (show WorkAt s (some cap) k n paid from ⟨cap,stock,Nat.le_refl _,short,hit⟩),?_⟩
  rintro extra ⟨lanes,other,_,witness,reached⟩
  exact opt.2 _ ⟨lanes,other,trivial,witness,reached⟩

theorem two_lanes_of_two_extra (opt : LeastWork s none k n cost) (high : 2^k < 2*n)
    (cheap : cost ≤ k+2) : LeastWork s (some 2) k n cost :=
  optimal_at_width opt high (by omega)

private theorem matches_iff (free : LeastWork s none k n a) (limited : LeastWork s (some cap) k n b) :
    Matches s cap k n ↔ a = b := by
  constructor
  · rintro ⟨cost,first,second⟩
    have ha := Nat.le_antisymm (free.2 _ first.1) (first.2 _ free.1)
    have hb := Nat.le_antisymm (limited.2 _ second.1) (second.2 _ limited.1)
    omega
  · rintro rfl; exact ⟨a,free,limited⟩

theorem stable_width_iff (s : Bool) (lanes : 2 ≤ cap) (pos : 0 < d) (late : stabilityThreshold d ≤ k) :
    Matches s cap k (2^k-d) ↔ Matches s cap (stabilityThreshold d) (2^(stabilityThreshold d)-d) := by
  obtain ⟨_,free⟩ := fixed_deficit_eventually s none trivial pos
  obtain ⟨_,limited⟩ := fixed_deficit_eventually s (some cap) lanes pos
  rw [matches_iff (free k late) (limited k late), matches_iff (free _ (Nat.le_refl _)) (limited _ (Nat.le_refl _))]
  omega

theorem all_depths_iff (s : Bool) (lanes : 2 ≤ cap) (pos : 0 < d) :
    (∀ k, d.log2+2 ≤ k → Matches s cap k (2^k-d)) ↔
    (∀ k, d.log2+2 ≤ k → k ≤ stabilityThreshold d → Matches s cap k (2^k-d)) := by
  refine ⟨fun h k lo _ => h k lo,?_⟩
  intro tested k lo
  by_cases early : k ≤ stabilityThreshold d
  · exact tested k lo early
  · exact (stable_width_iff s lanes pos (by omega)).mpr
      (tested _ (by unfold stabilityThreshold; omega) (Nat.le_refl _))

theorem fixed_deficit_width (s : Bool) (pos : 0 < d) (depth : d.log2+2 ≤ k)
    (lanes : 10*(d.log2+1) ≤ 3*cap) : Matches s cap k (2^k-d) := by
  have early (r : Nat) (lo : d.log2+2 ≤ r) (hi : r ≤ stabilityThreshold d) : Matches s cap r (2^r-d) := by
    have hd : d < 2^(r-1) := Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
    have scale : 2^r = 2^(r-1)*2 := by rw [← Nat.pow_succ]; congr 1; omega
    obtain ⟨cost,opt,cheap⟩ := least_binary_work s (bound := none) trivial (by omega : 2 ≤ r)
      (by omega : 0 < 2^r-d) (Nat.sub_le ..)
    exact ⟨cost,opt,optimal_at_width opt (by omega) (by unfold stabilityThreshold at hi; omega)⟩
  by_cases small : k ≤ stabilityThreshold d
  · exact early k depth small
  · exact (stable_width_iff s (by omega) pos (by omega)).mpr
      (early _ (by unfold stabilityThreshold; omega) (Nat.le_refl _))

end Chains.Width
