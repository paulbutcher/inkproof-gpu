/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Inkproof.Gpu

open Inkproof.Gpu Inkproof.Scene

/-- Series `j` as one envelope over 1840 columns, the columns of a chart on a 1920 pixel canvas. -/
def envelopeSeries (j : Nat) : DisplayList :=
  let items : List (Item Column) := (List.range 1840).map fun i =>
    let lo := (((i * 37 + j * 11) % 700 : Nat) : Int)
    .val ⟨((60 + i : Nat) : Int), (lo : Rat) / 3, ((lo + 20 : Int) : Rat) / 3⟩
  #[⟨0, .flat ⟨0, 0, 0, 255⟩, .envelope items⟩]

/-- The first frame of 600 such series, each a retained layer: its vertex words are 1.3 million columns' worth, which runs a browser out of WebAssembly memory when they are held as lists, or copied about. -/
def main : IO UInt32 := do
  let layers := (List.range 600).map fun j => Layer.stroke (envelopeSeries j)
  let (_, bytes) := strokeLayersBytes {} true 1920 800 layers layers ⟨255, 255, 255, 255⟩
  IO.println s!"frame bytes {bytes.size}"
  return 0
