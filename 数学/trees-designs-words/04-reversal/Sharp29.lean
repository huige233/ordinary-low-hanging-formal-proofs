import Lower4

namespace Reversal4

def sharpWord29 (i : Nat) : Fin 4 :=
  (#[0,0,0,0,0,1,2,2,3,1,2,3,0,1,2,3,0,1,2,3,1,2,2,3,0,0,0,0,0] : Array (Fin 4)).getD i 0

private def runEnd (i : Nat) : Nat :=
  if i < 5 then 5 else if i = 6 then 8 else if i = 21 then 23 else if 24 ≤ i then 29 else i + 1

private theorem runEnd_mono {i j : Nat} (h : i ≤ j) : runEnd i ≤ runEnd j := by
  unfold runEnd
  repeat (first | split | omega)

private theorem runEnd_gt : ∀ i : Fin 29, i.val < runEnd i.val := by decide

private theorem no_reverse_boundary : ∀ i t : Fin 29, runEnd i.val < 29 → 0 < t.val →
    ¬ (sharpWord29 (runEnd i.val - 1) = sharpWord29 t.val ∧
       sharpWord29 (runEnd i.val) = sharpWord29 (t.val - 1)) := by decide

private theorem reverse_stops {w : Nat → Fin 4} {i size target : Nat}
    (agree : ∀ k, k < 29 → w k = sharpWord29 k) (pos : 0 < size)
    (src : i + size ≤ 29) (dst : target + size ≤ 29)
    (rev : ∀ k, k < size → w (i + k) = w (target + (size - 1 - k))) : i + size ≤ runEnd i := by
  by_cases fits : i + size ≤ runEnd i
  · exact fits
  · have beyond := runEnd_gt ⟨i, by omega⟩
    change i < runEnd i at beyond
    let cut := runEnd i - 1 - i
    let back := target + (size - 1 - cut)
    have offset : i + cut = runEnd i - 1 := by dsimp [cut]; omega
    have next : i + (cut + 1) = runEnd i := by dsimp [cut]; omega
    have backPos : 0 < back := by dsimp [back, cut]; omega
    have backLt : back < 29 := by dsimp [back]; omega
    have prev : target + (size - 1 - (cut + 1)) = back - 1 := by dsimp [back, cut]; omega
    have first := rev cut (by dsimp [cut]; omega)
    have second := rev (cut + 1) (by dsimp [cut]; omega)
    change w (i + cut) = w back at first
    rw [offset, agree _ (by omega), agree _ backLt] at first
    rw [next, prev, agree _ (by omega), agree _ (by omega)] at second
    exact False.elim (no_reverse_boundary ⟨i, by omega⟩ ⟨back, backLt⟩ (by change runEnd i < 29; omega)
      backPos ⟨first, second⟩)

private def repeatTest (start stop size : Nat) : Bool :=
  (List.range size).all fun k => sharpWord29 (start + k) == sharpWord29 (stop + k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem no_repeat : ∀ (start : Fin 29) (size : Fin 13) (stop : Fin 29),
    0 < size.val → start.val + size.val + 4 ≤ stop.val → stop.val + size.val ≤ 29 →
    stop.val ≤ runEnd (runEnd (runEnd (runEnd (start.val + size.val)))) →
    repeatTest start.val stop.val size.val = false := by decide

theorem sharp29_any_extension (w : Nat → Fin 4) (agree : ∀ k, k < 29 → w k = sharpWord29 k) :
    ¬ OccursBy w 29 := by
  rintro ⟨h, ⟨hm, ha, hb, hc, hd, total, ta, tb, tc, td⟩, hx, hA, hB, hC, hD⟩
  have endA := reverse_stops agree ha (by omega) ta hA
  have endB := reverse_stops agree hb (by omega) tb hB
  have endC := reverse_stops agree hc (by omega) tc hC
  have endD := reverse_stops agree hd (by omega) td hD
  have full := Nat.le_trans endD (runEnd_mono (Nat.le_trans endC
    (runEnd_mono (Nat.le_trans endB (runEnd_mono endA)))))
  let stop := h.start + h.size + h.a + h.b + h.c + h.d
  have avoids := no_repeat ⟨h.start, by omega⟩ ⟨h.size, by omega⟩ ⟨stop, by dsimp [stop]; omega⟩
    hm (by dsimp [stop]; omega) total full
  have found : repeatTest h.start stop h.size = true := by
    apply List.all_eq_true.mpr
    intro k hk
    have bound := List.mem_range.mp hk
    have equal := hx k bound
    have left : h.start + k < 29 := by omega
    have right : h.start + (h.size + h.a + h.b + h.c + h.d) + k < 29 := by omega
    rw [agree _ left, agree _ right] at equal
    apply (beq_iff_eq _ _).mpr
    simpa only [stop, Nat.add_assoc] using equal
  exact Bool.noConfusion (avoids.symm.trans found)

theorem sharpWord29_avoids : ¬ OccursBy sharpWord29 29 := sharp29_any_extension sharpWord29 (by simp)

private theorem occursBy_mono {α : Type} {w : Nat → α} {n bound : Nat}
    (hit : OccursBy w n) (hn : n ≤ bound) : OccursBy w bound := by
  obtain ⟨h, ⟨hm, ha, hb, hc, hd, total, ta, tb, tc, td⟩, spells⟩ := hit
  exact ⟨h, ⟨hm, ha, hb, hc, hd, Nat.le_trans total hn, Nat.le_trans ta hn,
    Nat.le_trans tb hn, Nat.le_trans tc hn, Nat.le_trans td hn⟩, spells⟩

theorem four_letter_prefix_threshold (n : Nat) : (∀ w : Nat → Fin 4, OccursBy w n) ↔ 30 ≤ n := by
  constructor
  · intro allWords
    by_cases hn : 30 ≤ n
    · exact hn
    · exact False.elim (sharpWord29_avoids (occursBy_mono (allWords sharpWord29) (by omega)))
  · exact fun hn w => occursBy_mono (four_letters_by_thirty w) hn

#print axioms sharp29_any_extension
#print axioms sharpWord29_avoids
#print axioms four_letter_prefix_threshold

end Reversal4
