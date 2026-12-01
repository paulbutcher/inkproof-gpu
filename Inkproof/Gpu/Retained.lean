/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Inkproof.Gpu.Frame

namespace Inkproof.Gpu

/-- A run of commands as wire bytes: how many, and each in turn. -/
structure Piece where
  count : Nat
  body : ByteArray

def Piece.ofCmds (cs : List Cmd) : Piece :=
  ⟨cs.length, ⟨(cs.flatMap Cmd.encode).toArray⟩⟩

private def pushArg (b : ByteArray) : Arg → ByteArray
  | .u32 n => pushLe32 b n
  | .words ws => ws.foldl pushLe32 (pushLe32 b ws.length.toUInt32)

private def pushCmd (b : ByteArray) (c : Cmd) : ByteArray := c.args.foldl pushArg (b.push c.op)

private theorem pushArg_data (b : ByteArray) (a : Arg) : (pushArg b a).data.toList = b.data.toList ++ a.encode := by
  cases a with
  | u32 n => simp [pushArg, Arg.encode, pushLe32_data]
  | words ws => simp [pushArg, Arg.encode, foldl_pushLe32_data, pushLe32_data]

private theorem pushCmd_data (b : ByteArray) (c : Cmd) : (pushCmd b c).data.toList = b.data.toList ++ c.encode := by
  have : ∀ (as : List Arg) (b : ByteArray), (as.foldl pushArg b).data.toList = b.data.toList ++ encodeArgs as := by
    intro as
    induction as with
    | nil => intro b; simp [encodeArgs]
    | cons a as ih => intro b; simp [ih, pushArg_data, encodeArgs]
  simp [pushCmd, this, Cmd.encode, ByteArray.push]

private def ofCmdsBytes (cs : List Cmd) : Piece := ⟨cs.length, cs.foldl pushCmd ByteArray.empty⟩

/-- Writing straight into a byte array, which holds a byte in one byte where a list of them holds it in sixteen, so that the pieces of a frame of many thousands of columns fit in the browser's memory. -/
@[csimp] private theorem Piece.ofCmds_eq_ofCmdsBytes : @Piece.ofCmds = @ofCmdsBytes := by
  funext cs
  have key : ∀ (cs : List Cmd) (b : ByteArray),
      (cs.foldl pushCmd b).data.toList = b.data.toList ++ cs.flatMap Cmd.encode := by
    intro cs
    induction cs with
    | nil => intro b; simp
    | cons c cs ih => intro b; simp [ih, pushCmd_data]
  have h := key cs ByteArray.empty
  simp only [Piece.ofCmds, ofCmdsBytes]
  congr 1
  apply ByteArray.ext
  apply Array.ext'
  simpa using h.symm

/-- The wire form of an operation written onto `b`, an upload copying the bytes of its words. -/
private def pushOp (b : ByteArray) : Op → ByteArray
  | .upload h w => (pushLe32 (pushLe32 (b.push 1) h.toUInt32) w.length.toUInt32) ++ w.bytes
  | o => pushCmd b o.toCmd

private theorem pushOp_data (b : ByteArray) (o : Op) : (pushOp b o).data.toList = b.data.toList ++ o.toCmd.encode := by
  cases o with
  | upload h w =>
    simp [pushOp, Op.toCmd, Cmd.encode, encodeArgs, Arg.encode, pushLe32_data, Words.length_toList,
      Words.flatMap_toList, ByteArray.data_append, ByteArray.push]
  | _ => simp [pushOp, pushCmd_data]

/-- The buffer of the pieces in order, as `encode` gives it for their commands. -/
def Piece.join (ps : List Piece) : ByteArray :=
  ⟨(le32 (ps.map Piece.count).sum.toUInt32).toArray⟩ ++ ps.foldl (fun b p => b ++ p.body) ByteArray.empty

private def Piece.joinFast (ps : List Piece) : ByteArray :=
  ps.foldl (fun b p => b ++ p.body)
    (pushLe32 (ByteArray.emptyWithCapacity (ps.foldl (fun n p => n + p.body.size) 4)) (ps.map Piece.count).sum.toUInt32)

/-- Appended onto one array of the size of all the pieces, not onto a growing one and then copied. -/
@[csimp] private theorem Piece.join_eq_joinFast : @Piece.join = @Piece.joinFast := by
  funext ps
  have key : ∀ (l : List Piece) (b : ByteArray),
      (l.foldl (fun b p => b ++ p.body) b).data = b.data ++ (l.foldl (fun b p => b ++ p.body) ByteArray.empty).data := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons p l ih =>
      intro b
      simp only [List.foldl_cons]
      rw [ih (b ++ p.body), ih (ByteArray.empty ++ p.body)]
      simp [ByteArray.data_append, Array.append_assoc]
  have h0 : (pushLe32 (ByteArray.emptyWithCapacity (ps.foldl (fun n p => n + p.body.size) 4))
      (ps.map Piece.count).sum.toUInt32).data = (le32 (ps.map Piece.count).sum.toUInt32).toArray := by
    apply Array.ext'
    have e : (ByteArray.emptyWithCapacity (ps.foldl (fun n p => n + p.body.size) 4)).data.toList = [] := rfl
    have := pushLe32_data (ByteArray.emptyWithCapacity (ps.foldl (fun n p => n + p.body.size) 4))
      (ps.map Piece.count).sum.toUInt32
    rw [e, List.nil_append] at this
    simpa using this
  simp only [Piece.join, Piece.joinFast]
  apply ByteArray.ext
  rw [key, h0, ByteArray.data_append]

private theorem foldAppend_toList (l : List Piece) (b : ByteArray) :
    (l.foldl (fun b p => b ++ p.body) b).data.toList = b.data.toList ++ l.flatMap fun p => p.body.data.toList := by
  induction l generalizing b with
  | nil => simp
  | cons p l ih => simp [ih, ByteArray.data_append]

/-- The buffer of the pieces `ps` after the commands `head` and then `ops`, written onto one array of the size of all of it, so that a frame of many large uploads is never held twice. -/
def Piece.joinWith (head : List Cmd) (ops : List Op) (ps : List Piece) : ByteArray :=
  let room := ps.foldl (fun n p => n + p.body.size)
    (ops.foldl (fun n o => n + match o with | .upload _ w => w.bytes.size + 16 | _ => 16) (16 * head.length + 4))
  let b := pushLe32 (ByteArray.emptyWithCapacity room)
    (head.length + ops.length + (ps.map Piece.count).sum).toUInt32
  ps.foldl (fun b p => b ++ p.body) (ops.foldl pushOp (head.foldl pushCmd b))

theorem Piece.joinWith_eq (head : List Cmd) (ops : List Op) (ps : List Piece) :
    Piece.joinWith head ops ps = Piece.join (Piece.ofCmds (head ++ ops.map Op.toCmd) :: ps) := by
  have key : ∀ (cs : List Cmd) (b : ByteArray),
      (cs.foldl pushCmd b).data.toList = b.data.toList ++ cs.flatMap Cmd.encode := by
    intro cs
    induction cs with
    | nil => intro b; simp
    | cons c cs ih => intro b; simp [ih, pushCmd_data]
  have key2 : ∀ (os : List Op) (b : ByteArray),
      (os.foldl pushOp b).data.toList = b.data.toList ++ (os.map Op.toCmd).flatMap Cmd.encode := by
    intro os
    induction os with
    | nil => intro b; simp
    | cons o os ih => intro b; simp [ih, pushOp_data]
  have h0 := pushLe32_data (ByteArray.emptyWithCapacity
    (ps.foldl (fun n p => n + p.body.size)
      (ops.foldl (fun n o => n + match o with | .upload _ w => w.bytes.size + 16 | _ => 16) (16 * head.length + 4))))
    (head.length + ops.length + (ps.map Piece.count).sum).toUInt32
  have e : ∀ n, (ByteArray.emptyWithCapacity n).data.toList = [] := fun _ => rfl
  rw [e, List.nil_append] at h0
  unfold Piece.joinWith Piece.join
  apply ByteArray.ext
  apply Array.ext'
  rw [foldAppend_toList, key2, key, h0]
  simp only [ByteArray.data_append, Array.toList_append, foldAppend_toList]
  simp [Piece.ofCmds, List.flatMap_append, Nat.add_assoc]

private def segmentsOps (k : ByteArray → List ByteArray) : ByteArray → List Op → List ByteArray
  | cur, [] => k cur
  | cur, .upload h w :: os =>
    pushLe32 (pushLe32 (cur.push 1) h.toUInt32) w.length.toUInt32 :: w.bytes :: segmentsOps k ByteArray.empty os
  | cur, o :: os => segmentsOps k (pushCmd cur o.toCmd) os

private def segmentsOpsAcc (k : ByteArray → List ByteArray) :
    ByteArray → List Op → Array ByteArray → List ByteArray
  | cur, [], acc => acc.toList ++ k cur
  | cur, .upload h w :: os, acc =>
    segmentsOpsAcc k ByteArray.empty os
      ((acc.push (pushLe32 (pushLe32 (cur.push 1) h.toUInt32) w.length.toUInt32)).push w.bytes)
  | cur, o :: os, acc => segmentsOpsAcc k (pushCmd cur o.toCmd) os acc

private theorem segmentsOpsAcc_eq (k : ByteArray → List ByteArray) (os : List Op) :
    ∀ (cur : ByteArray) (acc : Array ByteArray),
      segmentsOpsAcc k cur os acc = acc.toList ++ segmentsOps k cur os := by
  induction os with
  | nil => intro cur acc; simp [segmentsOpsAcc, segmentsOps]
  | cons o os ih =>
    intro cur acc
    cases o with
    | upload h w => simp [segmentsOpsAcc, segmentsOps, ih]
    | _ => simp [segmentsOpsAcc, segmentsOps, ih]

/-- Constant stack in the number of uploads, which the browser needs. -/
private def segmentsOpsTR (k : ByteArray → List ByteArray) (cur : ByteArray) (os : List Op) : List ByteArray :=
  segmentsOpsAcc k cur os #[]

@[csimp] private theorem segmentsOps_eq_segmentsOpsTR : @segmentsOps = @segmentsOpsTR := by
  funext k cur os
  simp [segmentsOpsTR, segmentsOpsAcc_eq]

/-- The buffer of `Piece.joinWith head ops ps` as segments: the words of each upload are one, not copied, and the rest are written onto the segments between them. -/
def Piece.segmentsWith (head : List Cmd) (ops : List Op) (ps : List Piece) : List ByteArray :=
  segmentsOps (fun cur => [ps.foldl (fun b p => b ++ p.body) cur])
    (head.foldl pushCmd
      (pushLe32 ByteArray.empty (head.length + ops.length + (ps.map Piece.count).sum).toUInt32)) ops

private theorem foldl_pushCmd_data (cs : List Cmd) (b : ByteArray) :
    (cs.foldl pushCmd b).data.toList = b.data.toList ++ cs.flatMap Cmd.encode := by
  induction cs generalizing b with
  | nil => simp
  | cons c cs ih => simp [ih, pushCmd_data]

private theorem segmentsOps_flatMap (k : ByteArray → List ByteArray) (R : List UInt8)
    (hk : ∀ c, (k c).flatMap (fun s => s.data.toList) = c.data.toList ++ R) (os : List Op) (cur : ByteArray) :
    (segmentsOps k cur os).flatMap (fun s => s.data.toList) =
      cur.data.toList ++ (os.map Op.toCmd).flatMap Cmd.encode ++ R := by
  induction os generalizing cur with
  | nil => simp [segmentsOps, hk]
  | cons o os ih =>
    cases o with
    | upload h w =>
      simp [segmentsOps, ih, pushLe32_data, Op.toCmd, Cmd.encode, encodeArgs, Arg.encode, Words.length_toList,
        Words.flatMap_toList, ByteArray.push]
    | _ => simp [segmentsOps, ih, pushCmd_data, Op.toCmd]

theorem Piece.segmentsWith_data (head : List Cmd) (ops : List Op) (ps : List Piece) :
    (Piece.segmentsWith head ops ps).flatMap (fun s => s.data.toList) =
      (Piece.joinWith head ops ps).data.toList := by
  have key2 : ∀ (os : List Op) (b : ByteArray),
      (os.foldl pushOp b).data.toList = b.data.toList ++ (os.map Op.toCmd).flatMap Cmd.encode := by
    intro os
    induction os with
    | nil => intro b; simp
    | cons o os ih => intro b; simp [ih, pushOp_data]
  have h0 := pushLe32_data ByteArray.empty (head.length + ops.length + (ps.map Piece.count).sum).toUInt32
  have e : ByteArray.empty.data.toList = [] := rfl
  rw [e, List.nil_append] at h0
  have h1 := pushLe32_data (ByteArray.emptyWithCapacity
    (ps.foldl (fun n p => n + p.body.size)
      (ops.foldl (fun n o => n + match o with | .upload _ w => w.bytes.size + 16 | _ => 16) (16 * head.length + 4))))
    (head.length + ops.length + (ps.map Piece.count).sum).toUInt32
  have e1 : ∀ n, (ByteArray.emptyWithCapacity n).data.toList = [] := fun _ => rfl
  rw [e1, List.nil_append] at h1
  rw [Piece.segmentsWith, segmentsOps_flatMap _ (ps.flatMap fun p => p.body.data.toList)
    (fun c => by simp [foldAppend_toList]), Piece.joinWith, foldAppend_toList, key2, foldl_pushCmd_data, foldl_pushCmd_data, h0, h1]

theorem Piece.join_ofCmds (css : List (List Cmd)) :
    Piece.join (css.map Piece.ofCmds) = ⟨(encode css.flatten).toArray⟩ := by
  have key : ∀ (css : List (List Cmd)) (b : ByteArray),
      ((css.map Piece.ofCmds).foldl (fun b p => b ++ p.body) b).data =
        b.data ++ (css.flatten.flatMap Cmd.encode).toArray := by
    intro css
    induction css with
    | nil => intro b; simp
    | cons cs rest ih =>
      intro b
      simp [List.foldl_cons, ih, Piece.ofCmds, ByteArray.data_append, List.flatMap_append]
  have hc : ((css.map Piece.ofCmds).map (·.count)).sum = css.flatten.length := by
    induction css with
    | nil => simp
    | cons cs rest ih => simp_all [Piece.ofCmds]
  unfold Piece.join encode
  rw [List.map_map, show ((fun x => x.count) ∘ Piece.ofCmds) = List.length from rfl] at *
  apply ByteArray.ext
  rw [ByteArray.data_append, key]
  rw [hc]
  have : ByteArray.empty.data = #[] := rfl
  rw [this, Array.empty_append, List.append_toArray]

/-- The layer's tile under a view or on a pixel grid. -/
inductive TileKey where
  | pixel (w h : Nat)
  | view (w h : Nat) (v : View) (plot : Scene.Rect)
  deriving DecidableEq

def TileKey.tile : TileKey → Layer → Tile
  | .pixel w h, l => l.pixelTile w h
  | .view w h v plot, l => l.viewTile w h v plot

/-- Equality of layers, constant time when both are the same objects. -/
def Layer.same (a b : Layer) : Bool :=
  withPtrEq a.list b.list (fun _ => decide (a.list = b.list)) (by intro h; simp [h]) && wordsEq a.words b.words

theorem Layer.same_eq (a b : Layer) (h : a.same b = true) : a = b := by
  obtain ⟨l, w⟩ := a
  obtain ⟨l', w'⟩ := b
  simp only [Layer.same, Bool.and_eq_true] at h
  have h1 : decide (l = l') = true := h.1
  have h2 : decide (w = w') = true := h.2
  simp only [decide_eq_true_eq] at h1 h2
  rw [h1, h2]

/-- The draws of a layer whose buffers start at handle `b`, as bytes. -/
def layerPiece (key : TileKey) (l : Layer) (b : Nat) : Piece :=
  Piece.ofCmds ((tileDraws (fun _ => []) (key.tile l) b).map Op.toCmd)

/-- The draws of a layer in a tile, recorded once and replayed by every frame that draws the layer at the same handles. -/
structure Stream where
  key : TileKey
  layer : Layer
  base : Nat
  piece : Piece
  ok : piece = layerPiece key layer base

/-- The buffers a frame leaves on the GPU and the draws it recorded for its layers. -/
structure Retained where
  cache : Cache := {}
  streams : List Stream := []

def Stream.matches (key : TileKey) (l : Layer) (b : Nat) (s : Stream) : Bool :=
  decide (s.key = key) && s.base == b && s.layer.same l

def streamFor (r : Retained) (key : TileKey) (l : Layer) (b : Nat) : Stream :=
  match h : r.streams.find? (Stream.matches key l b) with
  | some s => ⟨key, l, b, s.piece, by
      have := List.find?_some h
      simp only [Stream.matches, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      obtain ⟨⟨hk, hb⟩, hl⟩ := this
      obtain rfl := Layer.same_eq _ _ hl
      rw [← hk, ← hb]; exact s.ok⟩
  | none => ⟨key, l, b, layerPiece key l b, rfl⟩

/-- The stream of a layer's draws at `key` and `b`: the one `r` holds, or else one recorded now. -/
theorem streamFor_piece (r : Retained) (key : TileKey) (l : Layer) (b : Nat) :
    (streamFor r key l b).piece = layerPiece key l b := by
  unfold streamFor
  split
  · rename_i s h
    have := List.find?_some h
    simp only [Stream.matches, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    obtain ⟨⟨hk, hb⟩, hl⟩ := this
    obtain rfl := Layer.same_eq _ _ hl
    show s.piece = layerPiece key s.layer b
    subst hk hb
    exact s.ok
  · rfl

/-- The setup of a frame of `layers` and the tiles `extra`: the cache, the operations that upload and delete buffers, and the handle of each tile's first buffer. -/
def retainedSetup (tess : Scene.Command → List UInt32) (c : Cache) (layers held : List Layer)
    (extra : List Tile) : Cache × List Op × List Nat :=
  compileSetup c (held.map (·.words)) (layers.map (·.words) ++ extra.map (·.cmds tess))

/-- The tiles of a frame, in the order they are drawn. -/
def retainedTiles (key : TileKey) (layers : List Layer) (extra : List Tile) : List Tile :=
  layers.map key.tile ++ extra

/-- The operations of a frame of `layers` under `key` and the tiles `extra`, drawn in that order. -/
def retainedOps (tess : Scene.Command → List UInt32) (c : Cache) (key : TileKey) (layers held : List Layer)
    (extra : List Tile) : List Op :=
  let r := retainedSetup tess c layers held extra
  r.2.1 ++ ((retainedTiles key layers extra).zip r.2.2).flatMap fun p => tileDraws tess p.1 p.2

/-- A frame whose setup is `ops` and whose layers' draws are replayed from `r` when it holds them, so that the work is that of the layers drawn, not of their commands, written by `join` from the setup's operations and the pieces of draws. -/
def retainedFrameWith {β : Type} (join : List Op → List Piece → β) (tess : Scene.Command → List UInt32)
    (r : Retained) (key : TileKey) (layers held : List Layer) (extra : List Tile) : Retained × β :=
  let s := retainedSetup tess r.cache layers held extra
  let used := (layers.zip (s.2.2.take layers.length)).map fun p => streamFor r key p.1 p.2
  let pieces := used.map (·.piece) ++
    ((extra.zip (s.2.2.drop layers.length)).map fun p => Piece.ofCmds ((tileDraws tess p.1 p.2).map Op.toCmd))
  let kept := r.streams.filter fun o =>
    s.1.entries.any (·.base == o.base) && !used.any fun n => n.base == o.base && n.layer.same o.layer
  (⟨s.1, used ++ kept⟩, join s.2.1 pieces)

/-- A frame as wire bytes whose layers' draws are replayed from `r` when it holds them, so that the work is that of the layers drawn, not of their commands. `head` leads the frame. -/
def retainedFrame (tess : Scene.Command → List UInt32) (r : Retained) (key : TileKey)
    (layers held : List Layer) (extra : List Tile) (head : List Cmd) : Retained × ByteArray :=
  retainedFrameWith (Piece.joinWith head) tess r key layers held extra

/-- A frame as `retainedFrame` gives it, in segments whose concatenation is its bytes, each upload's words a segment of their own, shared with the layer and not copied, so that a frame of hundreds of layers is not held a second time beside them. -/
def retainedFrameSegments (tess : Scene.Command → List UInt32) (r : Retained) (key : TileKey)
    (layers held : List Layer) (extra : List Tile) (head : List Cmd) : Retained × List ByteArray :=
  retainedFrameWith (Piece.segmentsWith head) tess r key layers held extra

/-- The wire bytes of one frame of `layers` in device pixels on a `w` by `h` target cleared to `bg`, as `strokeLayersFrame` draws them. A layer `r` holds the draws of is recognised by identity and replayed, so the frame costs time in the number of layers, not their commands, once a layer has been drawn under the same `w` and `h`. -/
def strokeLayersBytes (r : Retained) (fresh : Bool) (w h : Nat) (layers held : List Layer)
    (bg : Scene.Color) : Retained × ByteArray :=
  retainedFrame (fun _ => []) r (.pixel w h) layers held [] (frameSetup fresh bg)

/-- The wire bytes of one frame of `layers` in data coordinates under `v`, then `overlay` in device pixels, as `viewLayersFrame` draws them. A layer `r` holds the draws of is replayed as for `strokeLayersBytes`, under the same `w`, `h`, `v` and `plot`. -/
def viewLayersBytes (tess : Scene.Command → List UInt32) (r : Retained) (fresh : Bool) (w h : Nat)
    (v : View) (plot : Scene.Rect) (layers held : List Layer) (overlay : Scene.DisplayList)
    (bg : Scene.Color) : Retained × ByteArray :=
  retainedFrame tess r (.view w h v plot) layers held [pixelStrokeTile w h overlay] (frameSetup fresh bg)

/-- The segments of the frame `strokeLayersBytes` gives, whose concatenation is its bytes (`strokeLayersSegments_data`): each upload's words are a segment shared with its layer, so a first frame of hundreds of layers does not hold them a second time. The consumer joins the segments where memory is not the WebAssembly heap's. -/
def strokeLayersSegments (r : Retained) (fresh : Bool) (w h : Nat) (layers held : List Layer)
    (bg : Scene.Color) : Retained × List ByteArray :=
  retainedFrameSegments (fun _ => []) r (.pixel w h) layers held [] (frameSetup fresh bg)

/-- The segments of the frame `viewLayersBytes` gives, as `strokeLayersSegments` does for `strokeLayersBytes`. -/
def viewLayersSegments (tess : Scene.Command → List UInt32) (r : Retained) (fresh : Bool) (w h : Nat)
    (v : View) (plot : Scene.Rect) (layers held : List Layer) (overlay : Scene.DisplayList)
    (bg : Scene.Color) : Retained × List ByteArray :=
  retainedFrameSegments tess r (.view w h v plot) layers held [pixelStrokeTile w h overlay] (frameSetup fresh bg)

end Inkproof.Gpu
