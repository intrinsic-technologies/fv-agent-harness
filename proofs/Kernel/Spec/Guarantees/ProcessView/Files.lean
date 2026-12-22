import Kernel.Spec.Guarantees.ProcessView.Calls

/-! `0x200cae` is the return from `do_syscall` to `syscall_dispatch`. The scheduler can run other
processes after it, so the file can change again before the caller gets back to user mode. -/
set_option autoImplicit false
namespace Kernel.Spec.Guarantees.ProcessView.Files
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Elf

abbrev Inode := Fin 256
abbrev Description := Fin 128
abbrev Path := List (List UInt8)

def inode (u : Inode) := BitVec.ofNat 64 (0x222ae0 + 0x2068 * u.val)
def generation (m : Ram) (u : Inode) := ramReadU64 m (inode u)
def size (m : Ram) (u : Inode) := (ramReadU64 m (inode u + 8)).toNat
def mode (m : Ram) (u : Inode) := (ramReadU32 m (inode u + 16)).toNat
def owner (m : Ram) (u : Inode) := (ramReadU32 m (inode u + 20)).toNat
def parent (m : Ram) (u : Inode) := (ramReadU32 m (inode u + 24)).toNat

def byte (m : Ram) (u : Inode) (pos : Nat) : UInt8 :=
  let b := (ramReadU32 m (inode u + BitVec.ofNat 64 (104 + 4 * (pos / 4096)))).toNat
  if b = 0 then 0 else
    ramReadByte m (c6iMetalLayout.ramfsPool.base + BitVec.ofNat 64 ((b-1)*4096 + pos%4096))

def contents (m : Ram) (u : Inode) :=
  List.ofFn fun j : Fin (size m u) => byte m u j.val

def offset (m : Ram) (o : Description) := (ramReadU64 m (Transport.openFileAddr link o.val + 16)).toNat
def flags (m : Ram) (o : Description) := (ramReadU32 m (Transport.openFileAddr link o.val + 12)).toNat

def File (x : PlatformState) (i : Slot) (fd : Nat) (o : Description) (u : Inode) : Prop :=
  let m := x.cpu.external
  let a := Transport.openFileAddr link o.val
  (∃ f : Fin 32, f.val = fd ∧ descriptor x i f o) ∧
    ramReadU32 m (a + 4) ∈ [1,2] ∧ (ramReadU32 m (a + 8)).toNat = u.val

def nameAt (m : Ram) (u : Inode) (name : List UInt8) : Prop :=
  name.length ≤ 60 ∧ 0 ∉ name ∧
  ramReadByte m (inode u + BitVec.ofNat 64 (40 + name.length)) = 0 ∧
  ∀ j (h : j < name.length), ramReadByte m (inode u + BitVec.ofNat 64 (40+j)) = name[j]

inductive AtPath (m : Ram) : Path → Inode → Prop
  | root : AtPath m [] 0
  | child {path p u name} :
    AtPath m path p → mode m p &&& 0o170000 = 0o40000 →
    u ≠ 0 → generation m u ≠ 0 → ramReadU32 m (inode u + 28) = 1 →
    parent m u = p.val → nameAt m u name → AtPath m (path ++ [name]) u

/-- Follows the kernel resolver. Only successful lookups are interpreted by this normalization. -/
def normalized (base : Path) (raw : List UInt8) : Path :=
  ((raw.splitOn 47).foldl (fun acc part =>
    if part = [] ∨ part = [46] then acc
    else if part = [46,46] then acc.tail else part :: acc) base.reverse).reverse

def PathAt (x : PlatformState) (i : Slot) (v : Nat) (path : Path) : Prop :=
  ∃ raw : List UInt8, raw ≠ [] ∧ raw.length < 256 ∧ 0 ∉ raw ∧ BytesAt x i v (raw ++ [0]) ∧
    if raw.head? = some 47 then path = normalized [] raw
    else ∃ base u, AtPath x.cpu.external base u ∧
      (ramReadU32 x.cpu.external (Transport.proc link i + 724)).toNat = u.val ∧
      path = normalized base raw

def Can (m : Ram) (u : Inode) (uid want : Nat) : Prop :=
  let rights := if uid = owner m u then (mode m u >>> 6) &&& 7 else mode m u &&& 7
  rights &&& want = want

def CanMove (m : Ram) (uid : Nat) (path : Path) : Prop :=
  ∀ u (p : Inode), AtPath m path u → parent m u = p.val → Can m p uid 3

def Number (x : PlatformState) (i : Slot) : Prop :=
  let n := x.cpu.GPR[0].toNat
  n ∈ [4,8,10,11,12,14,15,22,23] ∨
    (n ∈ [0,1,5,6,28] ∧ ∃ o u, File x i x.cpu.GPR[7].toNat o u)

/-- An NMI at that PC can cause a second visit with the same result. -/
structure Applied (s : TraceStates) (j t : Nat) : Prop where
  order : j < t
  kernel : ∀ u, j < u → u ≤ t → (s u).cpu.CPL = 0
  pc : (s t).cpu.RIP = 0x200cae
  first : ∀ u, j < u → u < t → (s u).cpu.RIP ≠ 0x200cae

def Read (x y : PlatformState) (i : Slot) (fd va len ret : Nat) : Prop :=
  let m := x.cpu.external
  ∃ o u, File x i fd o u ∧ File y i fd o u ∧
    mode m u &&& 0o170000 = 0o100000 ∧ flags m o % 4 ≠ 1 ∧
    ret = min (min len 4096) (size m u - offset m o) ∧
    offset y.cpu.external o = offset m o + ret ∧
    BytesAt y i va (List.ofFn fun j : Fin ret => byte m u (offset m o + j.val))

def Write (x y : PlatformState) (i : Slot) (fd va len ret : Nat) : Prop :=
  let m := x.cpu.external
  ∃ o u, File x i fd o u ∧ File y i fd o u ∧
    mode m u &&& 0o170000 = 0o100000 ∧ flags m o % 4 ≠ 0 ∧
    ret ≤ min len 4096 ∧ (ret = 0 → len = 0) ∧
    let pos := if flags m o &&& 0x400 ≠ 0 then size m u else offset m o
    offset y.cpu.external o = pos + ret ∧
    (0 < ret → ∃ data : List UInt8, data.length = ret ∧ BytesAt x i va data ∧
      contents y.cpu.external u = (contents m u).take pos ++
        List.replicate (pos - size m u) 0 ++ data ++ (contents m u).drop (pos+ret))

def Open (x y : PlatformState) (i : Slot) (uid va bits ret : Nat) : Prop :=
  let m := x.cpu.external
  let n := y.cpu.external
  ∃ o u, File y i ret o u ∧ offset n o = 0 ∧ flags n o = bits &&& 0x403 ∧
    bits % 4 < 3 ∧ (bits &&& 0x200 ≠ 0 → size n u = 0) ∧
    ∀ path, PathAt x i va path → AtPath n path u ∧
      ((generation m u = 0 ∧ bits &&& 0x40 ≠ 0 ∧ owner n u = uid ∧ size n u = 0 ∧
        mode n u = 0o100000 + x.cpu.GPR[2].toNat % 512 ∧
        ∃ dir : Inode, parent n u = dir.val ∧ Can m dir uid 3) ∨
       (AtPath m path u ∧ generation m u = generation n u ∧
        Can m u uid ((if bits % 4 = 1 then 0 else 4) +
          if bits % 4 ≠ 0 ∨ bits &&& 0x200 ≠ 0 then 2 else 0)))

def Stat (x y : PlatformState) (i : Slot) (a b : Nat) : Prop :=
  let m := x.cpu.external
  ∀ path, PathAt x i a path → ∃ u, AtPath m path u ∧
    BytesAt y i b ((littleEndianBytes 1 8).data.toList ++
      (littleEndianBytes (generation m u).toNat 8).data.toList ++
      (littleEndianBytes (mode m u) 4).data.toList ++
      (littleEndianBytes (owner m u) 4).data.toList ++
      (littleEndianBytes (size m u) 8).data.toList)

def Seek (x y : PlatformState) (i : Slot) (fd whence ret : Nat) : Prop :=
  let m := x.cpu.external
  ∃ o u, File x i fd o u ∧ File y i fd o u ∧ offset y.cpu.external o = ret ∧
    let delta := x.cpu.GPR[6].toInt
    if mode m u &&& 0o170000 = 0o40000 then whence = 0 ∧ delta = 0 ∧ ret = 0
    else whence ≤ 2 ∧
      let base := if whence = 0 then 0 else if whence = 1 then offset m o else size m u
      (ret : Int) = (base : Int) + delta

def Candidate (m : Ram) (dir : Inode) (pos : Nat) (u : Inode) : Prop :=
  u ≠ 0 ∧ parent m u = dir.val ∧ ramReadU32 m (inode u + 28) ≠ 0 ∧
    pos < (generation m u).toNat

def dirent (m : Ram) (u : Inode) (name : List UInt8) : List UInt8 :=
  (littleEndianBytes (generation m u).toNat 8).data.toList ++
    [72,0,if mode m u &&& 0o170000 = 0o40000 then 4 else 8] ++ name ++
    List.replicate (61-name.length) 0

inductive Entries (m : Ram) (dir : Inode) : Nat → Nat → List UInt8 → Nat → Prop
  | full (pos) : Entries m dir pos 0 [] pos
  | done {pos cap} : (∀ u, ¬ Candidate m dir pos u) → Entries m dir pos cap [] pos
  | more {pos cap u name tail last} : Candidate m dir pos u →
      (∀ v, Candidate m dir pos v → (generation m u).toNat ≤ (generation m v).toNat) →
      nameAt m u name → Entries m dir (generation m u).toNat cap tail last →
      Entries m dir pos (cap+1) (dirent m u name ++ tail) last

def ListDir (x y : PlatformState) (i : Slot) (fd va len ret : Nat) : Prop :=
  let m := x.cpu.external
  72 ≤ len ∧ ∃ o u bytes, File x i fd o u ∧ File y i fd o u ∧
    mode m u &&& 0o170000 = 0o40000 ∧
    Entries m u (offset m o) (min len 4096 / 72) bytes (offset y.cpu.external o) ∧
    ret = bytes.length ∧ BytesAt y i va bytes

def Success (x y : PlatformState) (i : Slot) : Prop :=
  let m := x.cpu.external
  let n := y.cpu.external
  let uid := (Transport.procField link x i link.procUidOff).toNat
  let a := x.cpu.GPR[7].toNat
  let b := x.cpu.GPR[6].toNat
  let c := x.cpu.GPR[2].toNat
  let ret := y.cpu.GPR[0].toNat
  match x.cpu.GPR[0].toNat with
  | 0 => Read x y i a b c ret
  | 1 => Write x y i a b c ret
  | 4 => Open x y i uid a b ret
  | 5 => ret = 0 ∧ ∃ fd : Fin 32, fd.val = a ∧ ramReadU16 n (Transport.fdAddr link i fd) = 0
  | 6 => Seek x y i a c ret
  | 8 => ret = 0 ∧ Stat x y i a b
  | 10 => ret = 0 ∧ ∀ path, PathAt x i a path →
      ∃ u, AtPath m path u ∧ owner m u = uid ∧ mode n u % 512 = b % 512
  | 11 => ListDir x y i a b c ret
  | 12 => ret = 0 ∧ ∀ path, PathAt x i a path →
      ∃ u, AtPath n path u ∧ generation m u = 0 ∧ owner n u = uid ∧
        mode n u = 0o40000 + b % 512
  | 14 => ret = 0 ∧ ∀ path, PathAt x i a path →
      CanMove m uid path ∧ (∃ u, AtPath m path u) ∧ ¬ ∃ u, AtPath n path u
  | 15 => ret = 0 ∧ ∀ src dst, PathAt x i a src → PathAt x i b dst →
      CanMove m uid src ∧ CanMove m uid dst ∧
      ∃ u, AtPath m src u ∧ AtPath n dst u ∧ generation m u = generation n u
  | 22 => 0 < ret ∧ ∃ child : Slot, 3 ≤ child.val ∧
      (Transport.procField link y child link.procPidOff).toNat = ret ∧
      Transport.procField link y child link.procStateOff = 1 ∧
      ∀ fd o u, File x i fd o u → File y child fd o u
  | 23 => ret = 0 ∧ ∀ path, PathAt x i a path → ∃ u, AtPath m path u ∧ Can m u uid 1
  | 28 => ret = b ∧ ∃ o u, File x i a o u ∧ File y i b o u
  | _ => False

def Delta (x y : PlatformState) (i : Slot) : Prop :=
  let m := x.cpu.external
  let n := y.cpu.external
  ∀ u, generation n u ≠ 0 →
    (generation n u ≠ generation m u →
      generation m u = 0 ∧ size n u = 0 ∧ x.cpu.GPR[0].toNat ∈ [4,12]) ∧
    (generation n u = generation m u → contents n u ≠ contents m u →
      y.cpu.GPR[0].toInt ≥ 0 ∧ ∃ o,
        (x.cpu.GPR[0] = 1 ∧ File x i x.cpu.GPR[7].toNat o u ∧ 0 < y.cpu.GPR[0].toNat) ∨
        (x.cpu.GPR[0] = 4 ∧ File y i y.cpu.GPR[0].toNat o u ∧
          x.cpu.GPR[6].toNat &&& 0x200 ≠ 0 ∧ size n u = 0))

structure Effect (s : TraceStates) (i : Slot) (j t : Nat) : Prop where
  delta : Delta (s j) (s t) i
  result : (s t).cpu.GPR[0].toInt < 0 ∨ Success (s j) (s t) i
  mkdirExists : nr s j = 12 → (s t).cpu.GPR[0] = 0xffffffffffffffef →
    ∀ path, PathAt (s j) i (s j).cpu.GPR[7].toNat path →
      ∃ u, AtPath (s j).cpu.external path u

structure History (a : KernelArtifact) (s : TraceStates) (k stop : Nat) : Prop where
  applied : ∀ i j t, k ≤ j → t ≤ stop → Call a s i j → Number (s j) i →
    Applied s j t → Effect s i j t
  dispatched : ∀ i j l, k ≤ j → j < l → l ≤ stop → Call a s i j → Number (s j) i →
    (s l).cpu.CPL = 3 → ∃ t < l, Applied s j t
  returned : ∀ i j l, k ≤ j → l ≤ stop → Call a s i j → Number (s j) i →
    Next s i j l → ∃ t < l, Applied s j t ∧ (s l).cpu.GPR[0] = (s t).cpu.GPR[0] ∧
      Unchanged i (s t) (s l)

end Kernel.Spec.Guarantees.ProcessView.Files
