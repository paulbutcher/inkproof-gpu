/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Inkproof.Gpu.Wire

namespace Inkproof.Gpu

/-- A run of 32-bit words held as its little-endian bytes, which take four bytes a word where a list of them takes about thirty-two in the browser. -/
structure Words where
  bytes : ByteArray
  aligned : bytes.size % 4 = 0
  deriving DecidableEq

def Words.length (w : Words) : Nat := w.bytes.size / 4

theorem le32_length (n : UInt32) : (le32 n).length = 4 := rfl

theorem flatMap_le32_length (ws : List UInt32) : (ws.flatMap le32).length = 4 * ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [List.flatMap_cons, ih, le32_length]; omega

theorem size_flatMap_le32 (ws : List UInt32) : (ByteArray.mk (ws.flatMap le32).toArray).size = 4 * ws.length := by
  show (ws.flatMap le32).toArray.size = _
  rw [List.size_toArray, flatMap_le32_length]

def Words.ofList (ws : List UInt32) : Words :=
  ⟨⟨(ws.flatMap le32).toArray⟩, by rw [size_flatMap_le32]; omega⟩

def pushLe32 (b : ByteArray) (n : UInt32) : ByteArray :=
  (((b.push (UInt8.ofNat n.toNat)).push (UInt8.ofNat (n.toNat / 256))).push
    (UInt8.ofNat (n.toNat / 65536))).push (UInt8.ofNat (n.toNat / 16777216))

theorem pushLe32_data (b : ByteArray) (n : UInt32) : (pushLe32 b n).data.toList = b.data.toList ++ le32 n := by
  simp [pushLe32, le32, ByteArray.push]

theorem foldl_pushLe32_data (ws : List UInt32) (b : ByteArray) :
    (ws.foldl pushLe32 b).data.toList = b.data.toList ++ ws.flatMap le32 := by
  induction ws generalizing b with
  | nil => simp
  | cons w ws ih => simp [ih, pushLe32_data]

private def Words.ofListFast (ws : List UInt32) : Words :=
  ⟨ws.foldl pushLe32 (ByteArray.emptyWithCapacity (4 * ws.length)), by
    have h := congrArg List.length (foldl_pushLe32_data ws (ByteArray.emptyWithCapacity (4 * ws.length)))
    simp only [Array.length_toList, List.length_append, flatMap_le32_length] at h
    have : (ByteArray.emptyWithCapacity (4 * ws.length)).data.size = 0 := rfl
    simp only [ByteArray.size]
    omega⟩

/-- Written straight into a byte array of the size it needs, not through a list of bytes. -/
@[csimp] private theorem Words.ofList_eq_ofListFast : @Words.ofList = @Words.ofListFast := by
  funext ws
  have h := foldl_pushLe32_data ws (ByteArray.emptyWithCapacity (4 * ws.length))
  have e : (ByteArray.emptyWithCapacity (4 * ws.length)).data.toList = [] := rfl
  rw [e, List.nil_append] at h
  simp only [Words.ofList, Words.ofListFast]
  congr 1
  apply ByteArray.ext
  apply Array.ext'
  simpa using h.symm

@[simp] theorem Words.length_ofList (ws : List UInt32) : (Words.ofList ws).length = ws.length := by
  simp only [Words.length, Words.ofList, size_flatMap_le32]; omega

theorem Words.bytes_ofList (ws : List UInt32) : (Words.ofList ws).bytes.data.toList = ws.flatMap le32 := rfl

theorem size_pushLe32 (b : ByteArray) (n : UInt32) : (pushLe32 b n).size = b.size + 4 := by
  have h := congrArg List.length (pushLe32_data b n)
  simp only [Array.length_toList, List.length_append, le32_length] at h
  exact h

/-- No words, with room for `n` of them. -/
def Words.empty (n : Nat) : Words := ⟨ByteArray.emptyWithCapacity (4 * n), rfl⟩

theorem Words.bytes_empty (n : Nat) : (Words.empty n).bytes.data.toList = [] := rfl

/-- `w` followed by the word `n`. -/
def Words.push : Words → UInt32 → Words
  | ⟨b, h⟩, n => ⟨pushLe32 b n, by rw [size_pushLe32]; omega⟩

theorem Words.bytes_push (w : Words) (n : UInt32) :
    (w.push n).bytes.data.toList = w.bytes.data.toList ++ le32 n := pushLe32_data w.bytes n

/-- The words of `w`. -/
def Words.toList (w : Words) : List UInt32 :=
  ((decodeWords w.length w.bytes.data.toList).map Prod.fst).getD []

private def decodeWordsAcc : Nat → List UInt8 → List UInt32 → Option (List UInt32 × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | n + 1, bs, acc =>
    match get32 bs with
    | none => none
    | some (w, r) => decodeWordsAcc n r (w :: acc)

private theorem decodeWordsAcc_eq (n : Nat) :
    ∀ (bs : List UInt8) (acc : List UInt32),
      decodeWordsAcc n bs acc = (decodeWords n bs).map fun p => (acc.reverse ++ p.1, p.2) := by
  induction n with
  | zero => intro bs acc; simp [decodeWordsAcc, decodeWords]
  | succ n ih =>
    intro bs acc
    cases h : get32 bs with
    | none => simp [decodeWordsAcc, decodeWords, h]
    | some p =>
      obtain ⟨w, r⟩ := p
      simp only [decodeWordsAcc, h]
      rw [ih r (w :: acc)]
      simp only [decodeWords, h]
      rcases hd : decodeWords n r with _ | ⟨ws, r'⟩ <;> simp [hd]

private def Words.toListFast (w : Words) : List UInt32 :=
  ((decodeWordsAcc w.length w.bytes.data.toList []).map Prod.fst).getD []

/-- The same words as `Words.toList`, in constant stack. -/
@[csimp] private theorem Words.toList_eq_toListFast : @Words.toList = @Words.toListFast := by
  funext w
  simp only [Words.toList, Words.toListFast, decodeWordsAcc_eq]
  cases decodeWords w.length w.bytes.data.toList <;> simp

@[simp] theorem Words.toList_ofList (ws : List UInt32) : (Words.ofList ws).toList = ws := by
  have hl : (Words.ofList ws).length = ws.length := Words.length_ofList ws
  have := decodeWords_flatMap ws []
  simp only [List.append_nil] at this
  unfold Words.toList
  rw [hl]
  show ((decodeWords ws.length (ws.flatMap le32)).map Prod.fst).getD [] = ws
  rw [this]
  rfl

private theorem le32_ofNat (a b c d : UInt8) :
    le32 (UInt32.ofNat (a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat)) = [a, b, c, d] := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  simp only [le32, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp [UInt32.toNat_ofNat] <;> omega

private theorem decodeWords_aligned (n : Nat) :
    ∀ bs : List UInt8, bs.length = 4 * n →
      ∃ ws, decodeWords n bs = some (ws, []) ∧ ws.flatMap le32 = bs := by
  induction n with
  | zero => intro bs h; simp at h; simp [h, decodeWords]
  | succ n ih =>
    intro bs h
    rcases bs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩ <;> simp at h
    all_goals try omega
    · have hr : r.length = 4 * n := by omega
      obtain ⟨ws, hw, hf⟩ := ih r hr
      refine ⟨UInt32.ofNat (a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat) :: ws, ?_, ?_⟩
      · simp [decodeWords, get32, hw]
      · rw [List.flatMap_cons, hf, le32_ofNat]; rfl

@[simp] theorem Words.ofList_toList (w : Words) : Words.ofList w.toList = w := by
  have h4 : w.bytes.data.toList.length = 4 * w.length := by
    have := w.aligned
    have e : w.bytes.data.toList.length = w.bytes.size := Array.length_toList
    rw [e]
    unfold Words.length
    omega
  obtain ⟨ws, hw, hf⟩ := decodeWords_aligned w.length _ h4
  have : w.toList = ws := by unfold Words.toList; rw [hw]; rfl
  rw [this]
  obtain ⟨⟨d⟩, ha⟩ := w
  simp only [Words.ofList, Words.mk.injEq, ByteArray.mk.injEq]
  apply Array.ext'
  simpa using hf

theorem Words.ofList_inj {a b : List UInt32} (h : Words.ofList a = Words.ofList b) : a = b := by
  rw [← Words.toList_ofList a, h, Words.toList_ofList]

@[simp] theorem Words.length_toList (w : Words) : w.toList.length = w.length := by
  have := congrArg Words.length (Words.ofList_toList w)
  rwa [Words.length_ofList] at this

theorem Words.flatMap_toList (w : Words) : w.toList.flatMap le32 = w.bytes.data.toList := by
  have := congrArg (fun v => v.bytes.data.toList) (Words.ofList_toList w)
  simpa [Words.ofList] using this

instance : Repr Words := ⟨fun w _ => repr w.toList⟩

end Inkproof.Gpu
