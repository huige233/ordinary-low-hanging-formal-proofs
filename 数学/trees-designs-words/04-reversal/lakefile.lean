import Lake
open Lake DSL

package reversal4

@[default_target] lean_lib Reversal4 where
  roots := #[`Reversal4, `InfiniteAvoider, `LowerData, `Lower4, `Sharp29, `Index]
