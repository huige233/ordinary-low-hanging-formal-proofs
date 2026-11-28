import Reversal4
import LowerData

namespace Reversal4

structure Positions where
  size : Nat
  start : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  ta : Nat
  tb : Nat
  tc : Nat
  td : Nat

def Positions.inside (h : Positions) (bound : Nat) : Prop :=
  0 < h.size ∧ 0 < h.a ∧ 0 < h.b ∧ 0 < h.c ∧ 0 < h.d ∧
  h.start + h.size + h.a + h.b + h.c + h.d + h.size ≤ bound ∧
  h.ta + h.a ≤ bound ∧ h.tb + h.b ≤ bound ∧ h.tc + h.c ≤ bound ∧ h.td + h.d ≤ bound

instance (h : Positions) (bound : Nat) : Decidable (h.inside bound) := by
  unfold Positions.inside
  infer_instance

private def reverseAt {α : Type} (w : Nat → α) (start size target : Nat) : Prop :=
  ∀ j, j < size → w (start + j) = w (target + (size - 1 - j))

def Positions.spells {α : Type} (h : Positions) (w : Nat → α) : Prop :=
  Matches w h.start (h.size + h.a + h.b + h.c + h.d) h.size ∧
  reverseAt w (h.start + h.size) h.a h.ta ∧
  reverseAt w (h.start + h.size + h.a) h.b h.tb ∧
  reverseAt w (h.start + h.size + h.a + h.b) h.c h.tc ∧
  reverseAt w (h.start + h.size + h.a + h.b + h.c) h.d h.td

def OccursBy {α : Type} (w : Nat → α) (bound : Nat) : Prop :=
  ∃ h : Positions, h.inside bound ∧ h.spells w

theorem OccursBy.occurs {α : Type} {w : Nat → α} {bound : Nat} (hit : OccursBy w bound) : OccursPsi4 w := by
  obtain ⟨h, ⟨hm, ha, hb, hc, hd, _⟩, hX, hA, hB, hC, hD⟩ := hit
  exact ⟨h.start, h.size, h.a, h.b, h.c, h.d, hm, ha, hb, hc, hd, hX,
    ⟨h.ta, hA⟩, ⟨h.tb, hB⟩, ⟨h.tc, hC⟩, ⟨h.td, hD⟩⟩

private def equalAt (p : Nat → Nat) (start shift size : Nat) : Bool :=
  (List.range size).all fun j => p (start + j) == p (start + shift + j)

private def reverseTest (p : Nat → Nat) (start size target : Nat) : Bool :=
  (List.range size).all fun j => p (start + j) == p (target + (size - 1 - j))

private def hintOK (p : Nat → Nat) (n : Nat) (h : Positions) : Bool :=
  decide (h.inside n) && equalAt p h.start (h.size + h.a + h.b + h.c + h.d) h.size &&
  reverseTest p (h.start + h.size) h.a h.ta && reverseTest p (h.start + h.size + h.a) h.b h.tb &&
  reverseTest p (h.start + h.size + h.a + h.b) h.c h.tc &&
  reverseTest p (h.start + h.size + h.a + h.b + h.c) h.d h.td

private theorem equal_sound {w : Nat → Fin 4} {p : Nat → Nat} {labels : Nat → Fin 4} {n start shift size : Nat}
    (agree : ∀ i, i < n → w i = labels (p i)) (bound : start + shift + size ≤ n)
    (test : equalAt p start shift size = true) : Matches w start shift size := by
  simp [equalAt, List.all_eq_true] at test
  intro j hj
  rw [agree _ (by omega), agree _ (by omega), test j hj]

private theorem reverse_sound {w : Nat → Fin 4} {p : Nat → Nat} {labels : Nat → Fin 4} {n start size target : Nat}
    (agree : ∀ i, i < n → w i = labels (p i)) (src : start + size ≤ n) (dst : target + size ≤ n)
    (test : reverseTest p start size target = true) : reverseAt w start size target := by
  simp [reverseTest, List.all_eq_true] at test
  intro j hj
  rw [agree _ (by omega), agree _ (by omega), test j hj]

private theorem hint_sound {w : Nat → Fin 4} {p : Nat → Nat} {labels : Nat → Fin 4} {n bound : Nat} {h : Positions}
    (agree : ∀ i, i < n → w i = labels (p i)) (budget : n ≤ bound)
    (ok : hintOK p n h = true) : OccursBy w bound := by
  simp only [hintOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨inside, matchX⟩, revA⟩, revB⟩, revC⟩, revD⟩ := ok
  obtain ⟨hm, ha, hb, hc, hd, total, ta, tb, tc, td⟩ := inside
  exact ⟨h, ⟨hm, ha, hb, hc, hd, by omega, by omega, by omega, by omega, by omega⟩,
    equal_sound agree (by omega) matchX, reverse_sound agree (by omega) ta revA,
    reverse_sound agree (by omega) tb revB, reverse_sound agree (by omega) tc revC,
    reverse_sound agree (by omega) td revD⟩

private def fieldAt (data : ByteArray) (node slot : Nat) : Nat :=
  (data.get! (10 * node + slot)).toNat - 48

private def firstChild (entry : Nat → Nat) : Nat :=
  entry 1 + 32 * (entry 2 + 32 * (entry 3 + 32 * entry 4))

private def readHint (entry : Nat → Nat) : Positions :=
  ⟨entry 0, entry 1, entry 2, entry 3, entry 4, entry 5, entry 6, entry 7, entry 8, entry 9⟩

private def extend (p : Nat → Nat) (n value i : Nat) : Nat := if i = n then value else p i

private def verified (data : ByteArray) : Nat → Nat → Nat → Nat → (Nat → Nat) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, node, n, used, p =>
    let entry := fieldAt data node
    if entry 0 = 0 then
      (List.range (min 4 (used + 1))).all fun value =>
        verified data fuel (firstChild entry + value) (n + 1) (max used (value + 1)) (extend p n value)
    else hintOK p n (readHint entry)

private def exchange (a b j : Nat) := if j = a then b else if j = b then a else j

private theorem undo (a b j : Nat) : exchange a b (exchange a b j) = j := by
  by_cases first : j = a <;> by_cases second : j = b <;> by_cases same : a = b <;>
    simp_all [exchange]

private theorem stays {a b j : Nat} (left : a < 4) (right : b < 4) (old : j < 4) : exchange a b j < 4 := by
  unfold exchange
  split
  · exact right
  · split <;> assumption

private theorem verified_sound (data : ByteArray) (fuel node n used bound : Nat) (p : Nat → Nat)
    (w : Nat → Fin 4) (labels : Nat → Fin 4)
    (allLabels : ∀ x : Fin 4, ∃ j, j < 4 ∧ labels j = x)
    (usedBound : ∀ i, i < n → p i < used) (agree : ∀ i, i < n → w i = labels (p i))
    (budget : n + fuel ≤ bound + 1) (ok : verified data fuel node n used p = true) : OccursBy w bound := by
  induction fuel generalizing node n used p labels with
  | zero => simp [verified] at ok
  | succ fuel ih =>
    simp only [verified] at ok
    split at ok
    · obtain ⟨j, hj, labelJ⟩ := allLabels (w n)
      let value := min j used
      have hv : value < 4 := by dsimp [value]; omega
      have inRange : value < min 4 (used + 1) := by dsimp [value]; omega
      have old (i : Nat) (hi : i < n) : exchange value j (p i) = p i := by
        have prior := usedBound i hi
        by_cases hjUsed : j ≤ used
        · by_cases hit : p i = j <;> simp [value, Nat.min_eq_left hjUsed, exchange, hit]
        · have hmin : value = used := Nat.min_eq_right (by omega)
          simp [hmin, exchange, show p i ≠ used by omega, show p i ≠ j by omega]
      apply ih (firstChild (fieldAt data node) + value) (n + 1) (max used (value + 1)) (extend p n value)
        (fun index => labels (exchange value j index))
      · intro x
        obtain ⟨k, hk, hx⟩ := allLabels x
        exact ⟨exchange value j k, stays hv hj hk, by simpa only [undo] using hx⟩
      · intro i hi
        by_cases latest : i = n
        · simp [extend, latest]; omega
        · have prev := usedBound i (by omega)
          simp [extend, latest]; omega
      · intro i hi
        by_cases latest : i = n
        · simpa [extend, latest, exchange] using labelJ.symm
        · have prev : i < n := by omega
          simpa [extend, latest, old i prev] using agree i prev
      · omega
      · exact List.all_eq_true.mp ok value (List.mem_range.mpr inRange)
    · exact hint_sound agree (by omega) ok

set_option maxRecDepth 4096 in
private theorem certificate_passes : verified prefixCertificate 31 0 0 0 (fun _ => 0) = true := by native_decide

theorem four_letters_by_thirty (w : Nat → Fin 4) : OccursBy w 30 := by
  apply verified_sound prefixCertificate 31 0 0 0 30 (fun _ => 0) w (fun j => ⟨j % 4, by omega⟩)
  · intro x
    exact ⟨x.val, x.isLt, Fin.ext (Nat.mod_eq_of_lt x.isLt)⟩
  · omega
  · omega
  · decide
  · exact certificate_passes

theorem four_unavoidable (w : Nat → Fin 4) : OccursPsi4 w := (four_letters_by_thirty w).occurs

end Reversal4
