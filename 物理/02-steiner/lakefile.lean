import Lake
open Lake DSL

package steiner27

@[default_target] lean_lib Steiner27 where
  roots := #[`SteinerData, `Steiner27]
