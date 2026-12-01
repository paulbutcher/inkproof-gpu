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

/-- The first frame of 600 such series, each a retained layer, beside 600 MB of other data: the frame's segments share the layers' words, where `strokeLayersBytes` copies them into one array and runs this page out of WebAssembly memory. -/
def main : IO UInt32 := do
  let chunk := ByteArray.mk (Array.replicate 1000000 7)
  let ballast := (List.range 600).foldl (fun b _ => b ++ chunk) (ByteArray.emptyWithCapacity 600000000)
  let layers := (List.range 600).map fun j => Layer.stroke (envelopeSeries j)
  let (_, segments) := strokeLayersSegments {} true 1920 800 layers layers ⟨255, 255, 255, 255⟩
  IO.println s!"frame bytes {segments.foldl (fun n s => n + s.size) 0} {ballast.size}"
  return 0
