import Lean

namespace Reversal4

def Matches {α : Type} (w : Nat → α) (start shift length : Nat) : Prop :=
  ∀ j, j < length → w (start + j) = w (start + shift + j)

def ReversedFactor {α : Type} (w : Nat → α) (start length : Nat) : Prop :=
  ∃ target, ∀ j, j < length → w (start + j) = w (target + (length - 1 - j))

def OccursPsi4 {α : Type} (w : Nat → α) : Prop :=
  ∃ n m a b c d : Nat, 0 < m ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    Matches w n (m + a + b + c + d) m ∧
    ReversedFactor w (n + m) a ∧ ReversedFactor w (n + m + a) b ∧
    ReversedFactor w (n + m + a + b) c ∧ ReversedFactor w (n + m + a + b + c) d

def SquareFree {α : Type} (w : Nat → α) : Prop :=
  ∀ n p, 0 < p → ¬ Matches w n p p

private def phase (n : Nat) : Fin 7 := ⟨n % 7, by omega⟩

private def code (r : Fin 7) (a : Fin 3) : Fin 5 :=
  match r.val with
  | 0 | 3 => 0
  | 1 | 4 => 1
  | 6 => ⟨(a.val + 1) % 3 + 2, by omega⟩
  | _ => ⟨a.val + 2, by omega⟩

def ochemImage (source : Nat → Fin 3) (n : Nat) : Fin 5 :=
  code (phase n) (source (n / 7))

theorem codewords :
    (List.range 7).map (fun j => (ochemImage (fun _ => 0) j).val) = [0,1,2,0,1,2,3] ∧
    (List.range 7).map (fun j => (ochemImage (fun _ => 1) j).val) = [0,1,3,0,1,3,4] ∧
    (List.range 7).map (fun j => (ochemImage (fun _ => 2) j).val) = [0,1,4,0,1,4,2] := by
  decide

private def edges : List (Fin 5 × Fin 5) :=
  [(0,1), (1,2), (1,3), (1,4), (2,0), (3,0), (4,0), (2,3), (3,4), (4,2)]

private theorem local_edge : ∀ (r : Fin 7) (a b : Fin 3),
    (code r a, code (phase (r.val + 1)) (if r.val = 6 then b else a)) ∈ edges := by decide

private theorem opposite_edge : ∀ a b : Fin 5, (a,b) ∈ edges → (b,a) ∉ edges := by decide

private theorem image_edge (source : Nat → Fin 3) (n : Nat) :
    (ochemImage source n, ochemImage source (n + 1)) ∈ edges := by
  have hr : phase ((phase n).val + 1) = phase (n + 1) := by
    apply Fin.ext
    dsimp [phase]
    omega
  have ha : (if (phase n).val = 6 then source ((n + 1) / 7) else source (n / 7)) =
      source ((n + 1) / 7) := by
    split
    · rfl
    · rename_i h
      dsimp [phase] at h
      congr 1
      omega
  simpa only [ochemImage, hr, ha] using
    local_edge (phase n) (source (n / 7)) (source ((n + 1) / 7))

theorem reversed_length_one (source : Nat → Fin 3) (n length : Nat) (hp : 0 < length)
    (hr : ReversedFactor (ochemImage source) n length) : length = 1 := by
  by_cases hn : length = 1
  · exact hn
  exfalso
  obtain ⟨target, hr⟩ := hr
  have h0 : ochemImage source n = ochemImage source (target + (length - 2) + 1) := by
    have h := hr 0 hp
    simpa only [Nat.add_zero, show target + (length - 1 - 0) = target + (length - 2) + 1 by omega] using h
  have h1 : ochemImage source (n + 1) = ochemImage source (target + (length - 2)) := by
    have h := hr 1 (by omega)
    simpa only [show length - 1 - 1 = length - 2 by omega] using h
  have hreverse : (ochemImage source (n + 1), ochemImage source n) ∈ edges := by
    rw [h0, h1]
    exact image_edge source (target + (length - 2))
  exact opposite_edge _ _ (image_edge source n) hreverse

private def tag (a : Fin 5) : Nat := if a.val < 2 then a.val else 2

private def skeleton (r : Fin 7) : Nat :=
  match r.val with
  | 0 | 3 => 0
  | 1 | 4 => 1
  | _ => 2

private theorem code_tag : ∀ (r : Fin 7) (a : Fin 3), tag (code r a) = skeleton r := by decide

private theorem primitive_table : ∀ r k : Fin 7,
    (∀ j : Fin 7, skeleton (phase (r.val + j.val)) = skeleton (phase (r.val + k.val + j.val))) →
    k.val = 0 := by decide

private theorem short_table : ∀ r m : Fin 7, 0 < m.val →
    (∀ j : Fin 7, j.val < m.val →
      skeleton (phase (r.val + j.val)) = skeleton (phase (r.val + (m.val + 4) + j.val))) →
    (m.val + 4) % 7 = 0 := by decide

theorem alignment (source : Nat → Fin 3) (n m : Nat) (hm : 0 < m)
    (hit : Matches (ochemImage source) n (m + 4) m) : (m + 4) % 7 = 0 := by
  have same (j : Nat) (hj : j < m) :
      skeleton (phase (n + j)) = skeleton (phase (n + (m + 4) + j)) := by
    simpa only [ochemImage, code_tag] using congrArg tag (hit j hj)
  have leftPhase (j : Nat) : phase ((phase n).val + j) = phase (n + j) := by
    apply Fin.ext
    dsimp [phase]
    omega
  by_cases hshort : m < 7
  · apply short_table (phase n) ⟨m, hshort⟩ hm
    intro j hj
    change skeleton (phase ((phase n).val + j.val)) =
        skeleton (phase ((phase n).val + (m + 4) + j.val))
    have rightPhase : phase ((phase n).val + (m + 4) + j.val) = phase (n + (m + 4) + j.val) := by
      apply Fin.ext
      dsimp [phase]
      omega
    rw [leftPhase, rightPhase]
    exact same j.val hj
  · apply primitive_table (phase n) (phase (m + 4))
    intro j
    have rightPhase : phase ((phase n).val + (phase (m + 4)).val + j.val) =
        phase (n + (m + 4) + j.val) := by
      apply Fin.ext
      dsimp [phase]
      omega
    rw [leftPhase, rightPhase]
    exact same j.val (by omega)

private def informative (r : Fin 7) : Bool := r.val == 2 || r.val == 5 || r.val == 6

private def sampleOffset (r : Fin 7) : Fin 3 :=
  match r.val with
  | 0 | 3 => 2
  | 1 | 4 => 1
  | _ => 0

private theorem sample_table : ∀ r : Fin 7, informative (phase (r.val + (sampleOffset r).val)) = true := by
  decide

private theorem decode_table : ∀ (r : Fin 7) (a b : Fin 3),
    informative r = true → code r a = code r b → a = b := by decide

theorem image_repeat_forces_square (source : Nat → Fin 3) (n m : Nat) (hm : 0 < m)
    (hit : Matches (ochemImage source) n (m + 4) m) :
    ∃ start period : Nat, 0 < period ∧ Matches source start period period := by
  have aligned := alignment source n m hm hit
  let q := (m + 4) / 7
  let e := sampleOffset (phase n)
  have he : informative (phase ((phase n).val + e.val)) = true := sample_table (phase n)
  have samePhase : phase ((phase n).val + e.val) = phase (n + e.val) := by
    apply Fin.ext
    dsimp [phase]
    omega
  rw [samePhase] at he
  refine ⟨(n + e.val) / 7, q, by omega, ?_⟩
  intro j hj
  have equalCode := hit (e.val + 7 * j) (by omega)
  have ph1 : phase (n + (e.val + 7 * j)) = phase (n + e.val) := by
    apply Fin.ext
    dsimp [phase]
    omega
  have ph2 : phase (n + (m + 4) + (e.val + 7 * j)) = phase (n + e.val) := by
    apply Fin.ext
    dsimp [phase]
    omega
  have ix1 : (n + (e.val + 7 * j)) / 7 = (n + e.val) / 7 + j := by omega
  have ix2 : (n + (m + 4) + (e.val + 7 * j)) / 7 = (n + e.val) / 7 + q + j := by omega
  apply decode_table _ _ _ he
  simpa only [ochemImage, ph1, ph2, ix1, ix2] using equalCode

theorem ochem_avoids (source : Nat → Fin 3) (free : SquareFree source) :
    ¬ OccursPsi4 (ochemImage source) := by
  rintro ⟨n, m, a, b, c, d, hm, ha, hb, hc, hd, hit, ra, rb, rc, rd⟩
  have ea := reversed_length_one source _ _ ha ra
  have eb := reversed_length_one source _ _ hb rb
  have ec := reversed_length_one source _ _ hc rc
  have ed := reversed_length_one source _ _ hd rd
  have hit' : Matches (ochemImage source) n (m + 4) m := by
    simpa only [ea, eb, ec, ed, show m + 1 + 1 + 1 + 1 = m + 4 by omega] using hit
  obtain ⟨start, period, hp, squared⟩ := image_repeat_forces_square source n m hm hit'
  exact free start period hp squared

private theorem singleton_reversed {α : Type} (w : Nat → α) (n : Nat) : ReversedFactor w n 1 := by
  refine ⟨n, ?_⟩
  intro j hj
  have : j = 0 := by omega
  subst j
  rfl

theorem square_forces_image_occurrence (source : Nat → Fin 3) (n p : Nat) (hp : 0 < p)
    (squared : Matches source n p p) : OccursPsi4 (ochemImage source) := by
  let m := 7 * p - 4
  refine ⟨7 * n, m, 1, 1, 1, 1, by dsimp [m]; omega, by decide, by decide, by decide,
    by decide, ?_, singleton_reversed _ _, singleton_reversed _ _, singleton_reversed _ _,
    singleton_reversed _ _⟩
  intro j hj
  have span : m + 1 + 1 + 1 + 1 = 7 * p := by dsimp [m]; omega
  rw [span]
  have samePhase : phase (7 * n + 7 * p + j) = phase (7 * n + j) := by
    apply Fin.ext
    dsimp [phase]
    omega
  have ix1 : (7 * n + j) / 7 = n + j / 7 := by omega
  have ix2 : (7 * n + 7 * p + j) / 7 = n + p + j / 7 := by omega
  have same := squared (j / 7) (by dsimp [m] at hj; omega)
  simp only [ochemImage, samePhase, ix1, ix2, same]

theorem ochem_avoids_iff (source : Nat → Fin 3) :
    (¬ OccursPsi4 (ochemImage source)) ↔ SquareFree source := by
  constructor
  · intro avoids n p hp squared
    exact avoids (square_forces_image_occurrence source n p hp squared)
  · exact ochem_avoids source

end Reversal4
