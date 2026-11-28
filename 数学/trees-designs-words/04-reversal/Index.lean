import InfiniteAvoider
import Sharp29

namespace Reversal4

def Avoidable (alphabetSize : Nat) : Prop := ∃ w : Nat → Fin alphabetSize, ¬ OccursPsi4 w

private theorem occurrence_from_injection {α β : Type} {f : α → β} (injective : ∀ a b, f a = f b → a = b)
    {w : Nat → α} (hit : OccursPsi4 (fun i => f (w i))) : OccursPsi4 w := by
  obtain ⟨n, m, a, b, c, d, hm, ha, hb, hc, hd, repeatX, ⟨ta, ra⟩, ⟨tb, rb⟩, ⟨tc, rc⟩, ⟨td, rd⟩⟩ := hit
  exact ⟨n, m, a, b, c, d, hm, ha, hb, hc, hd, fun j h => injective _ _ (repeatX j h),
    ⟨ta, fun j h => injective _ _ (ra j h)⟩, ⟨tb, fun j h => injective _ _ (rb j h)⟩,
    ⟨tc, fun j h => injective _ _ (rc j h)⟩, ⟨td, fun j h => injective _ _ (rd j h)⟩⟩

theorem avoidability_index_five (size : Nat) : Avoidable size ↔ 5 ≤ size := by
  constructor
  · rintro ⟨w, free⟩
    by_cases enough : 5 ≤ size
    · exact enough
    exfalso
    let embed : Fin size → Fin 4 := fun x => ⟨x.val, by have := x.isLt; omega⟩
    have faithful : ∀ a b, embed a = embed b → a = b := fun _ _ eq => Fin.ext (congrArg (fun t : Fin 4 => t.val) eq)
    exact free (occurrence_from_injection faithful (four_unavoidable (fun i => embed (w i))))
  · intro enough
    let embed : Fin 5 → Fin size := fun x => ⟨x.val, by have := x.isLt; omega⟩
    have faithful : ∀ a b, embed a = embed b → a = b := fun _ _ eq => Fin.ext (congrArg (fun t : Fin size => t.val) eq)
    exact ⟨fun i => embed (infiniteAvoider i), fun hit => infiniteAvoider_avoids (occurrence_from_injection faithful hit)⟩

end Reversal4
