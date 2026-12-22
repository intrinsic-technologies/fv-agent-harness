import Kernel.Spec.LinkMap
import Harness.Spec.Agent.Handoff
import Harness.Spec.Agent.Service
import Harness.Spec.Channel.Harness.Workspace.Versions
import Harness.Spec.Channel.Harness.Workspace.Refinement

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Layout Harness.Spec.Runtime _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Workspace (Inode Owner Request Attempt Op Access Scenario Initial commandIndex Justified Attribution)
open Pipes (sent taken Frames)
open Disclosure hiding sent

/-! RAMFS layout of the pinned AWS metal kernel. Block 0 in the pointer
array is a hole. A nonzero pointer encodes the pool index plus one. -/
namespace KernelRamfs
abbrev inodes : Nat := 0x222ae0
abbrev stride : Nat := 0x2068
abbrev blk_bitmap : Nat := 0x429300
abbrev MAX_INODES : Nat := 256
abbrev MAX_FILE_BLOCKS : Nat := 2048
abbrev PAGE_SIZE : Nat := 4096
abbrev UID_ROOT : Nat := 0
abbrev UID_TOOLS : Nat := 2
abbrev S_IFREG : Nat := 0o100000
abbrev S_IFDIR : Nat := 0o40000
abbrev Slot := Fin MAX_INODES
abbrev INO_ROOT : Slot := 0
abbrev INO_SECRET : Slot := 1
abbrev INO_HOST_KEY : Slot := 2
abbrev INO_WORK : Slot := 3
abbrev Addr := BitVec 64

def addr (i : Slot) := BitVec.ofNat 64 (inodes + stride * i.val)
def nextId (m : Ram) := (ramReadU64 m 0x4292e0).toNat
def inoId (m : Ram) (i : Slot) := (ramReadU64 m (addr i)).toNat
def size (m : Ram) (i : Slot) := (ramReadU64 m (addr i + 8)).toNat
def mode (m : Ram) (i : Slot) := (ramReadU32 m (addr i + 16)).toNat
def uid (m : Ram) (i : Slot) := (ramReadU32 m (addr i + 20)).toNat
def parent (m : Ram) (i : Slot) := (ramReadU32 m (addr i + 24)).toNat
def nlink (m : Ram) (i : Slot) := (ramReadU32 m (addr i + 28)).toNat
def refs (m : Ram) (i : Slot) := (ramReadU32 m (addr i + 32)).toNat
def nameByte (m : Ram) (i : Slot) (j : Nat) :=
  ramReadByte m (addr i + BitVec.ofNat 64 (40 + j))
def Named (m : Ram) (i : Slot) (name : Bytes) : Prop :=
  name.length ≤ 60 ∧ 0 ∉ name ∧ nameByte m i name.length = 0 ∧
  ∀ j (h : j < name.length), nameByte m i j = name[j]
def block (m : Ram) (i : Slot) (j : Nat) :=
  (ramReadU32 m (addr i + BitVec.ofNat 64 (104 + 4 * j))).toNat
def marked (m : Ram) (b : Nat) :=
  (ramReadU64 m (BitVec.ofNat 64 (blk_bitmap + 8 * (b / 64)))).getLsbD (b % 64)
def pool (b off : Nat) :=
  c6iMetalLayout.ramfsPool.base + BitVec.ofNat 64 (b * PAGE_SIZE + off)
def byte (m : Ram) (i : Slot) (pos : Nat) : UInt8 :=
  let b := block m i (pos / PAGE_SIZE)
  if b = 0 then 0 else ramReadByte m (pool (b - 1) (pos % PAGE_SIZE))
def contents (m : Ram) (i : Slot) : Bytes :=
  List.ofFn fun j : Fin (size m i) => byte m i j.val

def Dir (m : Ram) (i : Slot) : Prop := mode m i &&& 0o170000 = S_IFDIR
def Linked (m : Ram) (i p : Slot) (name : Bytes) : Prop :=
  i ≠ INO_ROOT ∧ inoId m i ≠ 0 ∧ nlink m i = 1 ∧ parent m i = p.val ∧ Named m i name

/-- Paths here are after the syscall has resolved cwd and dot components. -/
inductive AtPath (m : Ram) : Workspace.Name → Slot → Prop where
  | root : AtPath m [] INO_ROOT
  | child {p i path name} : AtPath m path p → Dir m p → Linked m i p name →
      AtPath m (path ++ [name]) i

def procUid (m : Ram) (p : Fin 16) :=
  (ramReadU32 m (Roles.procAddr p + BitVec.ofNat 64 Kernel.Spec.KernelLinkMap.pinned.procUidOff)).toNat
def fdNum (m : Ram) (p : Fin 16) (fd : Fin 32) := (number m p fd).toNat % 65536
def ofAddr (o : Fin 128) :=
  let link := Kernel.Spec.KernelLinkMap.pinned
  BitVec.ofNat 64 (link.openFileTableBase + link.openFileStride * o.val)
def ofRefs (m : Ram) (o : Fin 128) := (ramReadU32 m (ofAddr o)).toNat
def kind (m : Ram) (o : Fin 128) := (ramReadU32 m (ofAddr o + 4)).toNat
def obj (m : Ram) (o : Fin 128) := (ramReadU32 m (ofAddr o + 8)).toNat
def flags (m : Ram) (o : Fin 128) := (ramReadU32 m (ofAddr o + 12)).toNat
def offset (m : Ram) (o : Fin 128) := (ramReadU64 m (ofAddr o + 16)).toNat

def FileFd (m : Ram) (p : Fin 16) (fd : Fin 32) (o : Fin 128) : Prop :=
  fdNum m p fd = o.val + 1 ∧ 0 < ofRefs m o ∧ (kind m o = 1 ∨ kind m o = 2)

def Opened (m : Ram) (o : Fin 128) (i : Slot) (h : Workspace.Handle) : Prop :=
  obj m o = i.val ∧ (kind m o = 2 ↔ Dir m i) ∧
  (kind m o = 1 → offset m o = h.pos) ∧
  flags m o % 4 < 3 ∧
  (h.flags.read = true ↔ flags m o % 4 ≠ 1) ∧
  (h.flags.write = true ↔ flags m o % 4 ≠ 0) ∧
  (h.flags.append = true ↔ flags m o &&& 0x400 ≠ 0)

def perm (m : Ram) (i : Slot) (user want : Nat) : Bool :=
  let bits := if user = uid m i then (mode m i >>> 6) &&& 7 else mode m i &&& 7
  (bits &&& want) == want

def openWant (f : Workspace.Flags) : Nat :=
  (if f.read then 4 else 0) + (if f.write || f.trunc then 2 else 0)

def MayMove (m : Ram) (user : Nat) (path : Workspace.Name) : Prop :=
  ∀ (i p : Slot), AtPath m path i → parent m i = p.val → perm m p user 3 = true

def Checked (m : Ram) (user : Nat) : Op → Prop
  | .openFile _ path f _ => 0 < openWant f ∧
      ∀ i, AtPath m path i → perm m i user (openWant f) = true
  | .chmod path _ => ∀ i, AtPath m path i → uid m i = user
  | .unlink path => MayMove m user path
  | .rename src dst => MayMove m user src ∧ MayMove m user dst
  | .exec path _ => ∀ i, AtPath m path i → perm m i user 1 = true
  | _ => True

/-- The pinned tools ELF and this projection use the 64 MiB base window.
The slot may also contain a huge-page arena beyond this window. -/
def userByte (p : Fin 16) (v : Addr) (j : Nat) :=
  c6iMetalLayout.slotBase p + BitVec.ofNat 64 (v.toNat - 2 ^ 32 + j)

def UserBytes (m : Ram) (p : Fin 16) (v : Addr) (b : Bytes) : Prop :=
  ∀ j (hj : j < b.length), 2 ^ 32 ≤ v.toNat ∧ v.toNat + j < 2 ^ 32 + 2 ^ 26 ∧
    PhysicalMemory.read m (userByte p v j) = some b[j]

def absolute (path : Workspace.Name) : Bytes :=
  if path.isEmpty then [47] else path.flatMap fun component => 47 :: component

def PathAt (m : Ram) (p : Fin 16) (v : Addr) (path : Workspace.Name) : Prop :=
  (absolute path).length < 256 ∧
  (∀ part ∈ path, 0 < part.length ∧ part.length ≤ 60 ∧ 0 ∉ part ∧ 47 ∉ part ∧
    part ≠ literal "." ∧ part ≠ literal "..") ∧
  UserBytes m p v (absolute path ++ [0])

def ArgvAt (m : Ram) (p : Fin 16) (v : Addr) (args : List Bytes) : Prop :=
  (∀ j (hj : j < args.length),
    0 ∉ args[j] ∧ UserBytes m p (ramReadU64 m (userByte p v (8 * j))) (args[j] ++ [0])) ∧
  ramReadU64 m (userByte p v (8 * args.length)) = 0

def nr : Op → Nat
  | .read .. => 0 | .write .. => 1 | .openFile .. => 4 | .close .. => 5
  | .seek .. => 6 | .stat .. => 8 | .chmod .. => 10 | .listDir .. => 11
  | .mkdir .. => 12 | .unlink .. => 14 | .rename .. => 15 | .fork .. => 22
  | .exec .. => 23 | .dup .. => 28

def OpenFlags (bits : Nat) (f : Workspace.Flags) : Prop :=
  (f.read = true ↔ bits % 4 ≠ 1) ∧ (f.write = true ↔ bits % 4 ≠ 0) ∧
  (f.create = true ↔ bits &&& 0x40 ≠ 0) ∧ (f.trunc = true ↔ bits &&& 0x200 ≠ 0) ∧
  (f.append = true ↔ bits &&& 0x400 ≠ 0)

def ArgsAt (m : Ram) (p : Fin 16) (a b c : Addr) : Op → Prop
  | .read fd n => a.toNat = fd ∧ c.toNat = n
  | .write fd data _ => a.toNat = fd ∧ c.toNat = data.length ∧ UserBytes m p b data
  | .openFile _ path f md => PathAt m p a path ∧ OpenFlags b.toNat f ∧ c.toNat = md
  | .close fd | .listDir fd | .seek fd _ => a.toNat = fd
  | .stat path | .unlink path => PathAt m p a path
  | .chmod path md | .mkdir path md => PathAt m p a path ∧ b.toNat = md
  | .rename src dst => PathAt m p a src ∧ PathAt m p b dst
  | .exec path args => PathAt m p a path ∧ ArgvAt m p b args
  | .dup src dst => a.toNat = src ∧ b.toNat = dst
  | .fork _ => True

def ResultAt (ret : Nat) (a : Attempt) : Prop :=
  if a.ok then
    match a.op with
    | .openFile fd .. => ret = fd
    | .write _ data n => ret = n ∧ n ≤ count data
    | .seek _ pos => ret = pos
    | .dup _ dst => ret = dst
    | .mkdir .. => ret = 0 ∨ ret = 2 ^ 64 - 17
    | .exec .. => True
    | _ => ret < 2 ^ 63
  else 2 ^ 63 ≤ ret

def Entered (r : KernelRun) (j : Nat) (p : Fin 16) : Prop :=
  (r.state j).cpu.CPL = 3 ∧ (r.state j).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
  (r.state (j + 1)).cpu.CPL = 0 ∧ (r.state (j + 1)).cpu.RIP = 0x207070

/-- Control and output pipes share the ABI with files, so the fd kinds matter here. -/
def WorkspaceEntry (r : KernelRun) (j : Nat) (p : Fin 16) : Prop :=
  let cpu := (r.state j).cpu
  let n := cpu.GPR[0].toNat
  Entered r j p ∧ procUid cpu.external p = UID_TOOLS ∧
    (n ∈ [4, 8, 10, 11, 12, 14, 15, 22, 23] ∨
     (n ∈ [0, 1, 5, 6, 28] ∧ ∃ (f : Fin 32) (o : Fin 128), f.val = cpu.GPR[7].toNat ∧ FileFd cpu.external p f o))
end KernelRamfs

open KernelRamfs

structure KernelRamfs (m : Ram) : Prop where
  layout : ramReadU64 m 0x20d000 = c6iMetalLayout.ramfsPool.base ∧
    (ramReadU64 m 0x20d008).toNat = c6iMetalLayout.ramfsPool.size
  bitmap : ∀ b < c6iMetalLayout.ramfsPool.size / PAGE_SIZE, KernelRamfs.marked m b = true →
    ∃ i j, j < MAX_FILE_BLOCKS ∧ block m i j = b + 1
  live : ∀ i, inoId m i ≠ 0 → inoId m i < nextId m ∧ size m i ≤ MAX_FILE_BLOCKS * PAGE_SIZE ∧
    nlink m i ≤ 1 ∧ (nlink m i = 1 ∨ refs m i > 0) ∧
    (Dir m i ∨ mode m i &&& 0o170000 = S_IFREG)
  distinct : ∀ i j, inoId m i ≠ 0 → inoId m i = inoId m j → i = j
  directory : ∀ i, i ≠ INO_ROOT → inoId m i ≠ 0 → nlink m i = 1 →
    ∃ path, AtPath m path i
  unique : ∀ p i j, AtPath m p i → AtPath m p j → i = j
  allocated : ∀ i j, j < MAX_FILE_BLOCKS → block m i j ≠ 0 →
    inoId m i ≠ 0 ∧ block m i j ≤ c6iMetalLayout.ramfsPool.size / PAGE_SIZE ∧
    KernelRamfs.marked m (block m i j - 1) = true ∧
    ∀ off < PAGE_SIZE, (PhysicalMemory.read m (pool (block m i j - 1) off)).isSome = true
  separate : ∀ i j u v, j < MAX_FILE_BLOCKS → v < MAX_FILE_BLOCKS →
    block m i j ≠ 0 → block m i j = block m u v → i = u ∧ j = v
  blockRange : ∀ i j, j < MAX_FILE_BLOCKS → block m i j ≠ 0 →
    j * PAGE_SIZE < size m i ∧ ¬ Dir m i
  parentRange : ∀ i, inoId m i ≠ 0 → parent m i < MAX_INODES
  cursor : (ramReadU64 m 0x4292e8).toNat < c6iMetalLayout.ramfsPool.size / (64 * PAGE_SIZE)

structure RamfsConcreteInv (m : Ram) : Prop extends KernelRamfs m where
  root : inoId m INO_ROOT = 1 ∧ parent m INO_ROOT = 0 ∧ nlink m INO_ROOT = 1 ∧
    uid m INO_ROOT = UID_ROOT ∧ mode m INO_ROOT = S_IFDIR + 0o755
  secret : Linked m INO_SECRET INO_ROOT (literal "secret") ∧ inoId m INO_SECRET = 2 ∧
    uid m INO_SECRET = UID_ROOT ∧ mode m INO_SECRET = S_IFDIR + 0o755
  key : Linked m INO_HOST_KEY INO_SECRET (literal "api_token") ∧ inoId m INO_HOST_KEY = 3 ∧
    uid m INO_HOST_KEY = UID_ROOT ∧ mode m INO_HOST_KEY = S_IFREG + 0o400
  work : Linked m INO_WORK INO_ROOT (literal "work") ∧ inoId m INO_WORK = 4 ∧
    uid m INO_WORK = UID_TOOLS ∧ Dir m INO_WORK
  descriptors : ∀ p fd o, FileFd m p fd o →
    ∃ i, obj m o = i.val ∧ inoId m i ≠ 0 ∧ refs m i > 0

/-- The abstract machine retains dead descriptions and unlinked contents after the kernel
frees their slots, so these maps are partial. -/
structure FsNames where
  inode : Inode → Option Slot
  ofile : Nat → Option (Fin 128)
  process : Owner → Option (Fin 16)

structure TableAt (m : Ram) (t : Workspace.Table) (x : FsNames) : Prop where
  keyId : x.inode (.initial 3) = some INO_HOST_KEY
  tools : x.process .tools = some 1
  running : ∀ w p, x.process w = some p → state m p = 1 ∨ state m p = 2
  processes : ∀ w p, x.process w = some p → procUid m p = UID_TOOLS ∧
    (w = .tools ∨ t.live w = true)
  processIds : ∀ w w' p, x.process w = some p → x.process w' = some p → w = w'
  inodeIds : ∀ i j u, x.inode i = some u → x.inode j = some u → i = j
  allLive : ∀ u, inoId m u ≠ 0 → ∃ i, x.inode i = some u
  metadata : ∀ i u, x.inode i = some u →
    inoId m u ≠ 0 ∧ t.mode i = mode m u % 512 ∧
      (∀ id, i = .initial id → inoId m u = id)
  paths : ∀ p i, t.lookup p = some i ↔ ∃ u, x.inode i = some u ∧ AtPath m p u
  descriptions : ∀ d d' o, x.ofile d = some o → x.ofile d' = some o → d = d'
  slots : ∀ w p, x.process w = some p → ∀ fd d, t.slots w fd = some d ↔
    ∃ (f : Fin 32) (o : Fin 128), f.val = fd ∧ x.ofile d = some o ∧ FileFd m p f o
  covered : ∀ w p, x.process w = some p → ∀ f o, FileFd m p f o → ∃ d, x.ofile d = some o
  opened : ∀ w p, x.process w = some p → ∀ f o d, FileFd m p f o → x.ofile d = some o →
    ∃ h i, t.descriptions d = some h ∧ x.inode h.inode = some i ∧ Opened m o i h

structure RepresentsFs (m : Ram) (st : Workspace.State) (x : FsNames) : Prop where
  inv : RamfsConcreteInv m
  table : TableAt m st.table x
  bytes : ∀ i u, x.inode i = some u → contents m u = st.files i

def SimulatesFs (m : Ram) (st : Workspace.State) : Prop := ∃ x, RepresentsFs m st x

def fsRam (r : KernelRun) (k : Nat) := (r.state k).cpu.external

structure KernelOp where
  request : Request
  applied : Option Op
  caller : Fin 16
  entry : Nat
  finish : Nat
  source : Option Slot

def KernelOp.issued (r : KernelRun) (op : KernelOp) (x : FsNames) : Prop :=
  ∀ a, op.request.attempt = some a →
    let cpu := (r.state op.entry).cpu
    let out := (r.state op.finish).cpu
    op.entry < op.finish ∧ Entered r op.entry op.caller ∧
    procUid cpu.external op.caller = UID_TOOLS ∧
    (match op.request, a.op with
     | .direct _ _, .exec .. => op.caller.val ≥ 3
     | _, _ => x.process op.request.owner = some op.caller) ∧
    cpu.GPR[0].toNat = nr a.op ∧
    ArgsAt cpu.external op.caller cpu.GPR[7] cpu.GPR[6] cpu.GPR[2] a.op ∧
    out.CPL = 3 ∧ out.CR3 = c6iMetalLayout.slotPml4 op.caller ∧ ResultAt out.GPR[0].toNat a ∧
    (let pid := Roles.procAddr op.caller + BitVec.ofNat 64 Kernel.Spec.KernelLinkMap.pinned.procPidOff
     ramReadU32 cpu.external pid = ramReadU32 out.external pid) ∧
    ∀ j, op.entry < j → j < op.finish → (r.state j).cpu.CPL = 3 →
      (r.state j).cpu.CR3 ≠ c6iMetalLayout.slotPml4 op.caller

def KernelOp.buffer (r : KernelRun) (op : KernelOp) (j : Nat) :=
  userByte op.caller (r.state op.entry).cpu.GPR[6] j

def KernelOp.returned (r : KernelRun) (k : Nat) (op : KernelOp) : Option Bytes :=
  match op.applied, op.source with
  | some (.read ..), some _ =>
    some (List.ofFn fun j : Fin (r.state op.finish).cpu.GPR[0].toNat =>
      ramReadByte (fsRam r op.finish) (op.buffer r j.val))
  | some (.exec ..), some i => some (contents (fsRam r k) i)
  | _, _ => none

def CopyAt (r : KernelRun) (k : Nat) (op : KernelOp) (x : FsNames)
    (rd : Workspace.Read) : Prop :=
  ∃ i, op.source = some i ∧ x.inode rd.file.inode = some i ∧
    match rd.via with
    | .descriptor fd =>
      (∃ n, op.applied = some (.read fd n) ∧ rd.want = min n chunkMax) ∧
      (∃ (f : Fin 32) (o : Fin 128), f.val = fd ∧
        x.process op.request.owner = some op.caller ∧ FileFd (fsRam r k) op.caller f o ∧
        kind (fsRam r k) o = 1 ∧ obj (fsRam r k) o = i.val ∧
        offset (fsRam r k) o = rd.file.pos) ∧
      (r.state op.finish).cpu.GPR[0].toNat = min rd.want (size (fsRam r k) i - rd.file.pos) ∧
      ((r.state op.finish).cpu.GPR[0].toNat ≠ 0 →
        2 ^ 32 ≤ (r.state op.entry).cpu.GPR[6].toNat ∧
        (r.state op.entry).cpu.GPR[6].toNat + (r.state op.finish).cpu.GPR[0].toNat ≤ 2 ^ 32 + 2 ^ 26) ∧
      ∀ j < (r.state op.finish).cpu.GPR[0].toNat,
        PhysicalMemory.read (fsRam r op.finish) (op.buffer r j) =
          some (byte (fsRam r k) i (rd.file.pos + j))
    | .image => ∃ path args, op.applied = some (.exec path args) ∧
        AtPath (fsRam r k) path i ∧ rd.file.pos = 0 ∧ rd.want = size (fsRam r k) i

def FileDelta (m m' : Ram) (x y : FsNames) (s : Workspace.State)
    (edit : Workspace.Edit) : Prop :=
  ∀ i u, y.inode i = some u →
    (x.inode i = some u ∧ inoId m' u = inoId m u ∧
      ∀ j, (contents m' u)[j]? =
        match edit with
        | .keep => (contents m u)[j]?
        | .clear a => if i = a then none else (contents m u)[j]?
        | .patch a pos data =>
          if i = a then
            if j < pos then (if size m u ≤ j then some 0 else (contents m u)[j]?)
            else if j < pos + data.length then data[j - pos]? else (contents m u)[j]?
          else (contents m u)[j]?) ∨
    (i = .created s.clock ∧ s.files i = [] ∧ inoId m' u ≥ nextId m ∧ size m' u = 0 ∧
      ∀ a pos data, edit = .patch a pos data → i ≠ a)

def Held (m : Ram) (x : FsNames) (i : Slot) : Prop :=
  ∃ w p fd o, x.process w = some p ∧ FileFd m p fd o ∧ obj m o = i.val

def ExistingOpen (m : Ram) (op : KernelOp) (i : Slot) : Prop :=
  ∃ fd path f md, op.applied = some (.openFile fd path f md) ∧ AtPath m path i

def FdDelta (m m' : Ram) (x y : FsNames) (op : KernelOp) : Prop :=
  ∀ i, Held m' y i → Held m x i ∨ ExistingOpen m op i ∨ nextId m ≤ inoId m' i

def EditAccess (m : Ram) (x : FsNames) (op : KernelOp) : Workspace.Edit → Prop
  | .keep => True
  | .clear a => ∀ i, x.inode a = some i → ExistingOpen m op i
  | .patch a _ _ => ∀ i, x.inode a = some i → Held m x i

structure KernelOpTransition (r : KernelRun) (k l : Nat) (op : KernelOp)
    (s : Workspace.State) (x y : FsNames) : Prop where
  times : k ≤ op.entry ∧ op.entry ≤ l ∧ op.finish = l
  issued : op.issued r x
  active : op.applied = (Workspace.observe s op.request).op
  checked : ∀ a, op.applied = some a → Checked (fsRam r k) UID_TOOLS a
  inv : RamfsConcreteInv (fsRam r l)
  table : TableAt (fsRam r l)
    (Workspace.advance s.table s.clock (Workspace.observe s op.request)) y
  handles : FdDelta (fsRam r k) (fsRam r l) x y op
  access : EditAccess (fsRam r k) x op (Workspace.observe s op.request).edit
  files : FileDelta (fsRam r k) (fsRam r l) x y s (Workspace.observe s op.request).edit
  copy : match (Workspace.observe s op.request).read? with
    | some rd => CopyAt r k op x rd
    | none => op.source = none
  resolved : ∀ a, op.applied = some a → (match a with
    | .read .. | .exec .. => op.source.isSome = true
    | _ => op.source = none)

def checkpoint (k : Nat) (ops : List KernelOp) : Nat := ops.foldl (fun _ a => a.finish) k

def replayFs (init : Workspace.Initial) (ops : List KernelOp) :=
  Workspace.run (Workspace.boot init) (ops.map KernelOp.request)

structure KernelTraceRefines (r : KernelRun) (k l : Nat) (init : Workspace.Initial)
    (reqs : List Request) (ops : List KernelOp) : Prop where
  driven : ops.map KernelOp.request = reqs
  complete : ∀ j p, k ≤ j → j < l → WorkspaceEntry r j p →
    ∃ a ∈ ops, a.entry = j ∧ a.caller = p ∧ a.request.attempt.isSome = true
  cert : ∃ names : Nat → FsNames,
    RepresentsFs (fsRam r k) (Workspace.boot init) (names k) ∧
    (∀ pre a post, ops = pre ++ a :: post →
      KernelOpTransition r (checkpoint k pre) a.finish a (replayFs init pre)
        (names (checkpoint k pre)) (names a.finish)) ∧
    checkpoint k ops ≤ l ∧
    TableAt (fsRam r l) (replayFs init ops).table (names (checkpoint k ops)) ∧
    RamfsConcreteInv (fsRam r l) ∧
    ∀ i, contents (fsRam r l) i = contents (fsRam r (checkpoint k ops)) i

def fsEvents (init : Workspace.Initial) (ops : List KernelOp) :=
  Workspace.events (Workspace.boot init) (ops.map KernelOp.request)

/-- Uses the real RSI at entry and RAX at its first user-mode return. -/
def KernelOp.readBuffer (op : KernelOp) (r : KernelRun) : Bytes :=
  List.ofFn fun j : Fin (r.state op.finish).cpu.GPR[0].toNat =>
    ramReadByte (fsRam r op.finish) (op.buffer r j.val)

def keyPath : Workspace.Name := [literal "secret", literal "api_token"]

def plannedTools (r : KernelRun) (k n : Nat) (s : Service) :=
  expected .command (agent s.settings.cfg (sent r k n .reply) (sent r k n .result)).writes

/-- A child is authorized by the `run` command that started it, with no trust in the child. -/
def ProviderOrSetup (r : KernelRun) (k n fuel : Nat) (s : Service)
    (server : ProviderLog) (q : Request) : Prop :=
  (∃ i x, q = .setup i x) ∨
  ∃ i c a, commandIndex q = some i ∧ CameFrom r k n s server i c ∧
    (commandsAt r k n fuel)[i]? = some c.frame ∧
    Tools.prepare c.frame = some a ∧ Tools.ValidAction c.frame a ∧
    c.tool = a.tool ∧ c.args = c.frame.body

structure KernelToolEffects (r : KernelRun) (k n : Nat) (s : Service)
    (server : ProviderLog) (init : Initial) (scenario : Scenario) (fuel stop : Nat)
    (ops : List KernelOp) : Prop where
  origins : ToolOrigins r k n s server init scenario fuel stop
  wire : Workspace.Refined init scenario (plannedTools r k n s) (fsEvents init ops)
  decoded : Workspace.Refined init scenario (commandsAt r k n fuel) (fsEvents init ops)
  intermediate : ∀ pre, pre <+: ops → SimulatesFs (fsRam r (checkpoint k pre)) (replayFs init pre)
  final : SimulatesFs (fsRam r (k + n)) (replayFs init ops)
  attempts : ∀ a ∈ ops, Workspace.Authorized scenario (commandsAt r k n fuel) a.request
  applied : ∀ pre a post action, ops = pre ++ a :: post → a.applied = some action →
    Justified scenario (commandsAt r k n fuel) (fsEvents init pre) a.request action ∧
    ProviderOrSetup r k n fuel s server a.request
  returned : ∀ pre a post data, ops = pre ++ a :: post →
    a.returned r (checkpoint k pre) = some data →
    ∃ rd, (Workspace.observe (replayFs init pre) a.request).read? = some rd ∧
      rd.data = data ∧
      Workspace.BoundRead (replayFs init pre) (Workspace.observe (replayFs init pre) a.request) rd ∧
      ∀ j b, data[j]? = some b →
        Attribution init scenario (commandsAt r k n fuel) (fsEvents init pre)
          rd.file.inode (rd.file.pos + j) b
  key : (∀ a ∈ ops, a.source ≠ some INO_HOST_KEY) ∧
    contents (fsRam r (k + n)) INO_HOST_KEY = contents (fsRam r k) INO_HOST_KEY

namespace ToolsBinary
open _root_.JobChannel.Harness.Workspace (Choices Scenario Attempt Request)
open _root_.JobChannel.Harness.Tools (Action)

abbrev CORE_HEADER : Nat := 5
abbrev CORE_MESSAGE : UInt8 := 7
abbrev CORE_SUCCESS : UInt8 := 0x80
abbrev CORE_ERROR : UInt8 := 0x81
abbrev CORE_ARGS_MAX : Nat := 65536
abbrev CORE_RESULT_MAX : Nat := 16384

def octet (n : BitVec 32) (i : Nat) := UInt8.ofBitVec ((n >>> (8 * i)).setWidth 8)
def encode_size (n : BitVec 32) : Bytes := [octet n 0, octet n 1, octet n 2, octet n 3]
def decode_size (a b c d : UInt8) : BitVec 32 :=
  a.toBitVec.setWidth 32 ||| (b.toBitVec.setWidth 32 <<< 8) |||
    (c.toBitVec.setWidth 32 <<< 16) ||| (d.toBitVec.setWidth 32 <<< 24)

def decodeBytes : Bytes → Option (BitVec 32)
  | [a, b, c, d] => some (decode_size a b c d)
  | _ => none

def header (f : Frame) : Bytes := f.tag :: encode_size (BitVec.ofNat 32 f.body.length)

def next : Bytes → Parse
  | t :: a :: b :: c :: d :: rest =>
    let n := (decode_size a b c d).toNat
    if decide (t < CORE_MESSAGE ∧ 0 < n ∧ n ≤ CORE_ARGS_MAX) then
      if n ≤ rest.length then .got ⟨t, rest.take n⟩ (rest.drop n) else .partialFrame
    else .invalid
  | _ => .partialFrame

def receive : Nat → Bytes → List Frame
  | 0, _ => []
  | fuel + 1, raw =>
    match next raw with
    | .got f tail => f :: receive fuel tail
    | _ => []

def tag (t : UInt8) : Option Tool :=
  if t ≥ CORE_MESSAGE then none else
  if t = 0 then some .listDir else if t = 1 then some .readFile else
  if t = 2 then some .writeFile else if t = 3 then some .stat else
  if t = 4 then some .chmod else if t = 5 then some .rename else some .run

def tool_args (f : Frame) : Option Action := do
  let t ← tag f.tag
  let pair ← Tools.object f.body
  let fields ← Tools.arrange t pair
  let first ← Tools.resolve t (Tools.arg fields 0)
  let second ← Tools.destination t fields
  return ⟨t, fields, first, second⟩

def scan (p : Workspace.Name) (operation : Workspace.Op) (c : Choices) : List Attempt :=
  if c.opened then
    ⟨.openFile 2 p {} 0, true⟩ ::
      (List.replicate c.reads ⟨operation, true⟩ ++
        (if c.success then [] else [⟨operation, false⟩]) ++ [⟨.close 2, c.closed⟩])
  else [⟨.openFile 2 p {} 0, false⟩]

def write_content (p : Workspace.Name) (b : Bytes) (c : Choices) : List Attempt :=
  let flags : Workspace.Flags := ⟨false, true, true, true, false⟩
  if c.opened then
    ⟨.openFile 2 p flags 0o644, true⟩ ::
      ((Workspace.writeFull b c.chunks).1 ++ [⟨.close 2, c.closed⟩])
  else [⟨.openFile 2 p flags 0o644, false⟩]

def invoke (t : UInt8) (a : Action) (c : Choices) : List Attempt :=
  let p := Workspace.work a.first
  if t = 0 then scan p (.listDir 2) c
  else if t = 1 then scan p (.read 2 8192) c
  else if t = 2 then write_content p a.value c
  else if t = 3 then [⟨.stat p, c.success⟩]
  else if t = 4 then (Workspace.mode a.value).toList.map fun md => ⟨.chmod p md, c.success⟩
  else if t = 5 then a.second.toList.map fun q => ⟨.rename p (Workspace.work q), c.success⟩
  else if c.pipe then ⟨.fork 0, c.forked⟩ ::
    (if c.forked && c.wired then
      [⟨.exec [literal "work", literal "bin", literal "tinycc"]
        [literal "tinycc", a.first.bytes], c.executed⟩] else [])
  else []

def dispatch (i : Nat) (f : Frame) (c : Choices) : List Request :=
  match tool_args f with
  | none => []
  | some a =>
    (invoke f.tag a c).map (.direct i) ++
      if f.tag == 6 && c.pipe && c.forked && c.wired && c.executed then
        c.children.map (fun x => .child i x.1 x.2) else []

def result (f : Frame) (c : Choices) : Frame :=
  if c.output.length > CORE_RESULT_MAX ∨ text c.output = false then
    ⟨CORE_ERROR, literal "tools: non-text or oversized output"⟩
  else ⟨if (tool_args f).any (fun a => Workspace.succeeded a c)
        then CORE_SUCCESS else CORE_ERROR, c.output⟩

def transmit (f : Frame) (rs : List Outcome) : Transfer :=
  let h := transfer (header f) rs
  if h.status = .complete then
    let payload := transfer f.body h.rest
    { payload with sent := h.sent ++ payload.sent }
  else { h with pending := h.pending ++ f.body }

def iteration (i : Nat) (f : Frame) (c : Choices) : List Request :=
  let response := result f c
  .start i f :: dispatch i f c ++ [.result i response (transmit response c.outcomes)]

def execute (s : Scenario) (i : Nat) : Nat → Bytes → List Request
  | 0, _ => []
  | fuel + 1, raw =>
    match next raw with
    | .got f tail =>
      let c := s.command i
      iteration i f c ++
        if (transmit (result f c) c.outcomes).status = .complete then
          execute s (i + 1) fuel tail else []
    | _ => []

def installed (s : Scenario) :=
  s.files.zipIdx.all (fun x => Workspace.installed x.1 (s.setup x.2))

def main (s : Scenario) (fuel : Nat) (raw : Bytes) : List Request :=
  Workspace.startup s ++ if installed s then execute s 0 fuel raw else []

end ToolsBinary

namespace Unified
structure WorkspaceRun where
  server : ProviderLog
  init : Initial
  scenario : Scenario
  fuel : Nat
  stop : Nat
  ops : List KernelOp

def WorkspaceRun.requests (w : WorkspaceRun) (x : Session) :=
  Workspace.cut w.scenario (commandsAt x.run x.start x.steps w.fuel) w.stop

def CommandOrigins (x : Session) (server : ProviderLog) :=
  ∀ {j : Nat} {v : UInt8},
    (Pipes.sent x.run x.start x.steps .command)[j]? = some v ∨
      (Pipes.taken x.run x.start x.steps .command)[j]? = some v →
    ∃ i c offset, CameFrom x.run x.start x.steps x.app server i c ∧
      j = (Harness.stream (((offered (x.app.book x.steps).replies).take i).map
        Harness.Call.frame)).length + offset ∧ c.frame.bytes[offset]? = some v

def KeyProtected (m : Ram) :=
  ∀ want : Nat, 0 < want → perm m INO_HOST_KEY UID_TOOLS want = false

structure KeyIsolation (x : Session) (ops : List KernelOp) : Prop where
  checkpoints : ∀ pre, pre <+: ops →
    KeyProtected (fsRam x.run (checkpoint x.start pre)) ∧
    contents (fsRam x.run (checkpoint x.start pre)) INO_HOST_KEY =
      contents (fsRam x.run x.start) INO_HOST_KEY
  excluded : ∀ a ∈ ops, a.source ≠ some INO_HOST_KEY
  final : KeyProtected (fsRam x.run x.clock) ∧
    contents (fsRam x.run x.clock) INO_HOST_KEY = contents (fsRam x.run x.start) INO_HOST_KEY

def PhysicalReads (x : Session) (w : WorkspaceRun) :=
  ∀ {j : Nat} {p : Fin 16}, x.start ≤ j → j < x.start + x.steps → WorkspaceEntry x.run j p →
    (x.run.state j).cpu.GPR[0].toNat = 0 →
    ∃ pre a post, w.ops = pre ++ a :: post ∧ a.entry = j ∧ a.caller = p ∧
      j < a.finish ∧ (x.run.state a.finish).cpu.CPL = 3 ∧
      (x.run.state a.finish).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
      (∀ u, j < u → u < a.finish → (x.run.state u).cpu.CPL = 3 →
        (x.run.state u).cpu.CR3 ≠ c6iMetalLayout.slotPml4 p) ∧
      ((x.run.state a.finish).cpu.GPR[0].toNat < 2 ^ 63 →
        ∃ rd i call, Workspace.commandIndex a.request = some i ∧
          CameFrom x.run x.start x.steps x.app w.server i call ∧
          (commandsAt x.run x.start x.steps w.fuel)[i]? = some call.frame ∧
          (Workspace.observe (replayFs w.init pre) a.request).read? = some rd ∧
          rd.via = .descriptor (x.run.state j).cpu.GPR[7].toNat ∧
          rd.want = min (x.run.state j).cpu.GPR[2].toNat chunkMax ∧
          rd.data = a.readBuffer x.run ∧
          ∀ u < (x.run.state a.finish).cpu.GPR[0].toNat,
            Attribution w.init w.scenario (commandsAt x.run x.start x.steps w.fuel)
              (fsEvents w.init pre) rd.file.inode (rd.file.pos + u)
              (ramReadByte (fsRam x.run a.finish) (userByte p (x.run.state j).cpu.GPR[6] u)))
end Unified

end JobChannel.HTTPS.Agent
