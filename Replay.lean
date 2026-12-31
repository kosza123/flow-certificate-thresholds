/- Native Lean 4 checker for the complete period 15120 tree.
   No FFI checker. Its execution is distinct from a kernel proof. -/
import Std
namespace Replay

def zeros (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [:n] do b := b.push 0
  return b

def zeroFloats (n : Nat) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity n
  for _ in [:n] do a := a.push 0
  return a

structure Level where
  m : Nat
  offset : Nat
  parent : Nat
  triple : Bool
  deriving Inhabited

def levels : Array Level := Id.run do
  let mut a : Array Level := #[]
  let mut off := Array.replicate 433 0
  let mut out := 0
  for i in [:432] do
    let m := 432 - i
    if 432 % m == 0 then
      let triples := 432 % (m*2) != 0
      let p := if triples then 3*m else 2*m
      if m != 432 then a := a.push ⟨m, out, off[p]!, triples⟩
      off := off.set! m out
      out := out + 4*m
  return a

-- 4 * (sum of divisors of 432) = 4 * 31 * 40.
def blank : FloatArray := zeroFloats 4960
def blankWeights : FloatArray := zeroFloats 432

@[inline] def maxima (free : @& ByteArray) (m : Nat) (a b c d : Float) : Float :=
  (if free[m]! != 0 then a else 0) +
  (if free[5*m]! != 0 then b else 0) +
  (if free[7*m]! != 0 then c else 0) +
  (if free[35*m]! != 0 then d else 0)

-- Float holds integers only, with every result below 2^53 in absolute value.
structure Peak where
  table : FloatArray
  a : Float
  b : Float
  c : Float
  d : Float
  deriving Inhabited

-- Tail recursion keeps the four running maxima unboxed.
partial def foldRows (h : FloatArray) (x w limit stride : USize) (third : Bool)
    (a b c d : Float) : Peak :=
  if w >= limit then ⟨h,a,b,c,d⟩
  else
    let y := x + stride
    let z := y + stride
    let p := h.get! x.toNat + h.get! y.toNat + (if third then h.get! z.toNat else 0)
    let q := h.get! (x+1).toNat + h.get! (y+1).toNat + (if third then h.get! (z+1).toNat else 0)
    let r := h.get! (x+2).toNat + h.get! (y+2).toNat + (if third then h.get! (z+2).toNat else 0)
    let s := h.get! (x+3).toNat + h.get! (y+3).toNat + (if third then h.get! (z+3).toNat else 0)
    let h := h.set! w.toNat p
    let h := h.set! (w+1).toNat q
    let h := h.set! (w+2).toNat r
    let h := h.set! (w+3).toNat s
    foldRows h (x+4) (w+4) limit stride third (max a p) (max b q) (max c r) (max d s)

def capacity (free : @& ByteArray) (table : FloatArray) : Float := Id.run do
  let mut h := table
  let mut total := 0.0
  for lev in levels do
    let stride := 4 * lev.m
    let p := foldRows h lev.parent.toUSize lev.offset.toUSize (lev.offset + stride).toUSize
      stride.toUSize lev.triple 0 0 0 0
    h := p.table
    total := total + maxima free lev.m p.a p.b p.c p.d
  return total

def initFree : ByteArray := Id.run do
  let mut f := zeros 15121
  for d in [8:15121] do
    if 15120 % d == 0 then f := f.set! d 1
  return f

structure Axis where
  used : ByteArray
  rep : Array Nat
  deriving Inhabited

def axis (p n scale : Nat) (old : Axis) (m r : Nat) : Axis := Id.run do
  let mut used := old.used
  let mut rep := Array.replicate n 0
  let mut change := false
  let mut q := 1
  for _ in [:4] do
    q := q * p
    if q ≤ n && m % q == 0 then
      let k := q + r % q
      if used[k]! == 0 then
        change := true
        used := used.set! k 1
  if !change && old.rep.size > 0 then return old
  q := 1
  for _ in [:4] do
    let prev := q
    q := q * p
    if q ≤ n then
      for u in [:prev] do
        let mut first := rep[u]!
        for _ in [:p] do
          if first < q && used[q+first]! != 0 then first := first + prev
        for i in [:p] do
          let a := u + prev*i
          rep := rep.set! a (if used[q+a]! != 0 then a else first)
  for i in [:n] do rep := rep.set! i (scale * rep[i]!)
  return ⟨used,rep⟩

-- Low to high: x:9, representative:9, demand:6, a:3, b:3.
@[inline] def encode (x y t a b : Nat) := x + 512 * (y + 512 * (t + 64*(a + 8*b)))
@[inline] def coord (v : Nat) := v % 512
@[inline] def representative (v : Nat) := v / 512 % 512
@[inline] def demand (v : Nat) := v / 262144 % 64
@[inline] def rows (v : Nat) := v / 16777216 % 8
@[inline] def cols (v : Nat) := v / 134217728

structure State where
  live : Array Nat
  two : Axis
  three : Axis
  deriving Inhabited

def full : State :=
  ⟨(Array.range 432).map (fun x => encode x x 35 5 7), ⟨zeros 56,#[]⟩, ⟨zeros 56,#[]⟩⟩

def narrow (st : @& State) (m g r : Nat) : State := Id.run do
  let two := axis 2 16 81 st.two m r
  let three := axis 3 27 352 st.three m r
  let mut live := Array.emptyWithCapacity st.live.size
  for v in st.live do
    let x := coord v
    let mut t := demand v
    let mut a := rows v
    let mut b := cols v
    if x % m == r then
      if g == 1 then t := 0
      else if g == 5 then
        t := t - b
        a := a - 1
      else if g == 7 then
        t := t - a
        b := b - 1
      else t := t - 1
    if t > 0 then
      let y := (two.rep[x%16]! + three.rep[x%27]!) % 432
      live := live.push (encode x y t a b)
  return ⟨live,two,three⟩

@[inline] def readWord (buf : @& ByteArray) (pos : Nat) : Nat :=
  buf[pos]!.toNat + 256*buf[pos+1]!.toNat

def leaf (buf : @& ByteArray) (start width : Nat) (live : @& Array Nat)
    (free : @& ByteArray) : Nat × Float := Id.run do
  let mut pos := start
  let mut weights := blankWeights
  for v in live do
    let x := coord v
    if x == representative v then
      if pos + width > buf.size then return (pos,0)
      let w := if width == 1 then buf[pos]!.toNat else if width == 2 then readWord buf pos
               else readWord buf pos + 65536*readWord buf (pos+2)
      pos := pos + width
      weights := weights.set! x w.toUInt64.toFloat
  let mut hist := blank
  let mut lhs := 0.0
  let mut at0 := 0.0
  let mut at1 := 0.0
  let mut at2 := 0.0
  let mut at3 := 0.0
  for v in live do
    let w := weights.get! (representative v)
    let t := demand v
    let u := w * t.toUInt64.toFloat
    let r := w * (min t (cols v)).toUInt64.toFloat
    let c := w * (min t (rows v)).toUInt64.toFloat
    let j := coord v * 4
    hist := hist.set! j u
    hist := hist.set! (j+1) r
    hist := hist.set! (j+2) c
    hist := hist.set! (j+3) w
    lhs := lhs + u
    at0 := max at0 u
    at1 := max at1 r
    at2 := max at2 c
    at3 := max at3 w
  let rhs := maxima free 432 at0 at1 at2 at3 + capacity free hist
  return (pos, lhs-rhs)

structure Stats where
  pos : Nat
  nodes : Nat := 0
  leaves : Nat := 0
  gap : Nat := 1 <<< 60
  deriving Inhabited, Repr

def branches (st : @& State) (m : Nat) : Array Nat := Id.run do
  let mut seen := zeros m
  for v in st.live do seen := seen.set! (representative v % m) 1
  let mut a := #[]
  for i in [:m] do
    if seen[i]! != 0 then a := a.push i
  return a

abbrev Range := Nat × Nat
abbrev Job := Nat × Task (Except String Stats)

structure Work extends Stats where
  cuts : List Range := []
  jobs : List Job := []
  deriving Inhabited

partial def walk (buf : @& ByteArray) (st : @& State) (free : @& ByteArray)
    (s : Work) : Except String Work := do
  let i := s.pos
  if i+2 > buf.size then throw s!"short opcode at {i} node {s.nodes}"
  if st.live.isEmpty then throw s!"zero demand at {i}"
  if let (start,stop) :: rest := s.cuts then
    if start < i then throw s!"missed cut at {start}"
    if start == i then
      let job := Task.spawn fun _ =>
        (walk buf st free {pos:=i}).map Work.toStats
      return {s with pos:=stop, cuts:=rest, jobs:=(stop,job) :: s.jobs}
  let op := readWord buf i
  if op ≤ 2 then
    let (pos,gap) := leaf buf (i+2) (if op == 0 then 4 else op) st.live free
    if gap ≤ 0 then throw s!"invalid leaf at {i}, node {s.nodes}, gap {gap}"
    return {s with pos, nodes:=s.nodes+1, leaves:=s.leaves+1, gap:=min s.gap gap.toUInt64.toNat}
  if op > 15120 || free[op]! == 0 then throw s!"bad split {op} at {i}"
  let g := Nat.gcd op 35
  let m := op/g
  let f := free.set! op 0
  let mut out := {s with pos := i+2, nodes := s.nodes+1}
  for r in branches st m do
    out ← walk buf (narrow st m g r) f out
  return out

def readCuts (name : String) : IO (List Range) := do
  let mut last := 0
  let mut cuts := []
  for line in (← IO.FS.lines name) do
    let [a,b] := line.splitOn " " | throw (IO.userError "bad cut")
    let some l := a.toNat? | throw (IO.userError "bad start")
    let some r := b.toNat? | throw (IO.userError "bad end")
    unless last ≤ l && l < r do throw (IO.userError "overlapping or empty cut")
    last := r
    cuts := (l,r) :: cuts
  return cuts.reverse

def check (buf : ByteArray) (cuts : List Range) : IO Stats := do
  let s ← IO.ofExcept (walk buf (narrow full 8 1 0) (initFree.set! 8 0) {pos:=0,cuts})
  unless s.cuts.isEmpty && s.pos == buf.size do throw (IO.userError "unused cuts or bytes")
  let mut t := s.toStats
  for (stop,job) in s.jobs.reverse do
    let a ← IO.ofExcept job.get
    if a.pos != stop then throw (IO.userError s!"subtree ended at {a.pos}, expected {stop}")
    t := {t with nodes:=t.nodes+a.nodes, leaves:=t.leaves+a.leaves, gap:=min t.gap a.gap}
  return t

end Replay
open Replay

def main (args : List String) : IO Unit := do
  let cuts ← match args with
    | [] => pure []
    | [file] => readCuts file
    | _ => throw (IO.userError "Usage: replay [ranges.txt] < tree")
  let input ← IO.getStdin
  let mut bytes := ByteArray.emptyWithCapacity 1304647912
  repeat
    let b ← input.read 1048576
    if b.isEmpty then break
    if bytes.size + b.size > 1304647912 then throw (IO.userError "oversize tree")
    bytes := bytes ++ b
  let t ← check bytes cuts
  unless t.pos == 1304647912 && t.nodes == 44994648 && t.leaves == 39533018 && t.gap == 1 do
    throw (IO.userError s!"unexpected tree statistics {repr t}")
  IO.println s!"VERIFIED 8:0 calls {t.nodes} leaves {t.leaves} min_gap {t.gap} bytes {t.pos}"

