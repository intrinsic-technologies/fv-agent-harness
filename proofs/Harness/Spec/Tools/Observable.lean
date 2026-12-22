import Harness.Spec.Tools.Args
import Harness.Spec.Tools.Effects
import Harness.Spec.Tools.WorkspaceRefinement
import Kernel.Spec.Guarantees.ProcessView.Files

variable [deployment : Harness.Spec.Deployment]

/-! Calls are counted at SYSCALL, including a last call interrupted in the kernel.
The return from do_syscall and the next user step of the caller, when present, give two
separate observations of its result. -/
set_option autoImplicit false

namespace Harness.Spec.Headline
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (BytesAt User Next pid descriptor)
open JobChannel (Bytes)
open JobChannel.Harness
open JobChannel.HTTPS.Agent

namespace ToolIO

def frames (r : KernelRun) (k n : Nat) : List Frame :=
  let raw := Pipes.taken r k n .command
  drain .command raw.length raw

def Current (r : KernelRun) (k j i : Nat) (f : Frame) : Prop :=
  let seen := frames r k (j-k)
  seen.length = i + 1 ∧ seen[i]? = some f ∧
    Pipes.taken r k (j-k) .command = stream seen

/-- tools.c: the static args array where main receives the command body. -/
def argsBuffer : Nat := 0x10001c0d0

/-- tools.c: `path_a`, the first path output of tool_args. -/
def firstPathBuffer : Nat := 0x10002c0d0

/-- tools.c: `path_b`, the destination path output of tool_args for rename. -/
def secondPathBuffer : Nat := 0x100040220

/-- tools.c: the static value array of invoke, for the file contents or the mode string. -/
def valueBuffer : Nat := 0x100030210

/-- tools.c: return address of the call to tool_args in invoke, at the test of its return value. -/
def toolArgsReturnPC : BitVec 64 := 0x1000018d9

/-- tools.c: the first tag comparison in invoke on the success path after tool_args. -/
def dispatchPC : BitVec 64 := 0x1000018e1

/-- EBX holds the command tag across the call to tool_args. -/
def Decoded (r : KernelRun) (k j : Nat) : Prop :=
  let x := r.state j
  ∃ i f, Current r k j i f ∧
    x.cpu.GPR[3].toNat = f.tag.toNat ∧ BytesAt x 1 argsBuffer f.body ∧
    x.cpu.GPR[0] = (if (Tools.prepare f).isSome then 1 else 0) ∧
    ∀ a, Tools.prepare f = some a →
      Tools.ValidAction f a ∧
      BytesAt x 1 firstPathBuffer (ToolsArgs.outputs a).first ∧
      BytesAt x 1 secondPathBuffer (ToolsArgs.outputs a).second ∧
      BytesAt x 1 valueBuffer (ToolsArgs.outputs a).value

def Dispatch (r : KernelRun) (j : Nat) : Prop :=
  User r.state j 1 ∧ (r.state j).cpu.RIP = dispatchPC

def Accepted (r : KernelRun) (k j i : Nat) (f : Frame) (a : Tools.Action) : Prop :=
  Current r k j i f ∧ Tools.prepare f = some a ∧ Tools.ValidAction f a ∧
  ∃ u, k ≤ u ∧ u < j ∧ Dispatch r u ∧ Current r k u i f

end ToolIO

def CommandsAccepted (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j, k ≤ j → j ≤ k+n → ProcessView.User r.state j 1 →
    ((r.state j).cpu.RIP = ToolIO.toolArgsReturnPC → ToolIO.Decoded r k j) ∧
    (ToolIO.Dispatch r j → ToolIO.Decoded r k j ∧ (r.state j).cpu.GPR[0] = 1)

namespace ToolIO
open ProcessView.Files (AtPath File PathAt Applied)
open Workspace (Attempt Op Request)

/-- A forked copy still runs tools through its execve. A successful execve installs the next
image in the same slot and PID. -/
def ToolsImage (r : KernelRun) (k j : Nat) (p : Fin 16) : Prop :=
  p = 1 ∨ (3 ≤ p.val ∧
    (∃ h t, k ≤ h ∧ t < j ∧ Transport.entered Runtime.large r.state h 1 ∧
      (r.state h).cpu.GPR[0] = 22 ∧ Applied r.state h t ∧
      (r.state t).cpu.GPR[0].toNat = (pid r.state j p).toNat) ∧
    ¬ ∃ h t, k ≤ h ∧ t < j ∧ Transport.entered Runtime.large r.state h p ∧
      pid r.state h p = pid r.state j p ∧ (r.state h).cpu.GPR[0] = 23 ∧
      Applied r.state h t ∧ (r.state t).cpu.GPR[0] = 0)

def PipeFd (x : PlatformState) (p : Fin 16) (fd : Nat) : Prop :=
  ∃ (f : Fin 32) (o : Fin 128), fd = f.val ∧ descriptor x p f o ∧
    KernelRamfs.kind x.cpu.external o ∈ [3,4]

/-- Every path system call, fork and exec, plus calls on descriptions other than pipes.
For dup2 both the source and a potentially displaced file matter. -/
def FileNumber (x : PlatformState) (p : Fin 16) : Prop :=
  let nr := x.cpu.GPR[0].toNat
  (4 ≤ nr ∧ nr ≤ 17 ∧ nr ≠ 5) ∨ nr ∈ [22,23] ∨
  (nr ∈ [0,1,2,3,5,28,29] ∧ ¬ PipeFd x p x.cpu.GPR[7].toNat) ∨
  (nr = 28 ∧ ∃ o u, File x p x.cpu.GPR[6].toNat o u)

noncomputable def fileCalls (r : KernelRun) (k n : Nat) : List (Nat × Fin 16) := by
  classical
  exact (List.range n).filterMap fun d => do
    let j := k+d
    let p ← c6iMetalLayout.activeSlotOfCR3 (r.state j).cpu.CR3
    if Transport.entered Runtime.large r.state j p ∧ ToolsImage r k j p ∧
      FileNumber (r.state j) p then some (j,p) else none

/-- The ramfs has no symlinks. -/
def WorkPath (x : PlatformState) (p : Fin 16) (v : Nat) (path : Workspace.Name) : Prop :=
  let m := x.cpu.external
  PathAt x p v path ∧ AtPath m [literal "work"] KernelRamfs.INO_WORK ∧
  (∃ parts, path = literal "work" :: parts ∧ parts.all Tools.partOK = true) ∧
  ∀ u, AtPath m path u →
    ∀ other, AtPath m other u → ∃ suffix, other = literal "work" :: suffix

def WorkFd (x : PlatformState) (p : Fin 16) (fd : Nat) : Prop :=
  ∃ o u, File x p fd o u ∧
    ∀ path, AtPath x.cpu.external path u → ∃ suffix, path = literal "work" :: suffix

def OpenedAt (r : KernelRun) (k j : Nat) (p : Fin 16) (fd : Nat) (u : KernelRamfs.Slot)
    (path : Workspace.Name) (h : Nat) : Prop :=
  k ≤ h ∧ Transport.entered Runtime.large r.state h p ∧ (r.state h).cpu.GPR[0] = 4 ∧
  WorkPath (r.state h) p (r.state h).cpu.GPR[7].toNat path ∧
  ∃ t o, t < j ∧ Applied r.state h t ∧ (r.state t).cpu.GPR[0].toInt ≥ 0 ∧
    (r.state t).cpu.GPR[0].toNat = fd ∧ AtPath (fsRam r t) path u ∧
    ∀ l, t ≤ l → l ≤ j → File (r.state l) p fd o u ∧
      KernelRamfs.inoId (fsRam r l) u = KernelRamfs.inoId (fsRam r t) u

def DescriptorOrigin (r : KernelRun) (k j : Nat) (p : Fin 16) (op : Op) : Prop :=
  match op with
  | .read fd _ | .write fd .. | .close fd | .listDir fd =>
    ∃ u path h, OpenedAt r k j p fd u path h
  | _ => True

def Arguments (x : PlatformState) (p : Fin 16) (op : Op) : Prop :=
  let a := x.cpu.GPR[7]
  let b := x.cpu.GPR[6]
  let c := x.cpu.GPR[2]
  x.cpu.GPR[0].toNat = KernelRamfs.nr op ∧
  match op with
  | .openFile _ path flags md =>
    WorkPath x p a.toNat path ∧ b.toNat = (if flags = {} then 0 else 0x241) ∧
    (flags = {} ∨ flags = Workspace.replaceFlags) ∧ c.toNat = md
  | .mkdir path md | .chmod path md => WorkPath x p a.toNat path ∧ b.toNat = md
  | .stat path => WorkPath x p a.toNat path
  | .rename src dst => WorkPath x p a.toNat src ∧ WorkPath x p b.toNat dst
  | .read fd want => a.toNat = fd ∧ WorkFd x p fd ∧ c.toNat = want
  | .write fd offer _ =>
    a.toNat = fd ∧ WorkFd x p fd ∧ c.toNat = offer.length ∧ BytesAt x p b.toNat offer
  | .close fd => a.toNat = fd ∧ WorkFd x p fd
  | .listDir fd => a.toNat = fd ∧ WorkFd x p fd ∧ c.toNat = 8192
  | .fork _ => p = 1
  | .exec path args => 3 ≤ p.val ∧ WorkPath x p a.toNat path ∧
    KernelRamfs.ArgvAt x.cpu.external p b args ∧ KernelRamfs.ArgvAt x.cpu.external p c []
  | _ => False

/-- Polling the network pseudo-descriptor is also network use. -/
def NoNetwork (x : PlatformState) (p : Fin 16) : Prop :=
  x.cpu.GPR[0] ≠ 34 ∧ x.cpu.GPR[0] ≠ 35 ∧
  (x.cpu.GPR[0] = 30 → x.cpu.GPR[6] = 1 ∧
    ∃ fd, PipeFd x p fd ∧ BytesAt x p x.cpu.GPR[7].toNat [UInt8.ofNat fd,0,0,0])

def ModelCall : Request → Bool
  | .direct .. | .setup .. => true
  | _ => false

def Issued (r : KernelRun) (k j : Nat) (p : Fin 16) (q : Request) : Prop :=
  match q with
  | .setup _ a => p = 1 ∧ Pipes.taken r k (j-k) .command = [] ∧ Arguments (r.state j) p a.op
  | .direct i a => (p = 1 ∨ (∃ path args, a.op = .exec path args)) ∧
    (∃ f act, Accepted r k j i f act ∧ Workspace.Direct act a.op) ∧
    Arguments (r.state j) p a.op
  | _ => False

def Outcome (r : KernelRun) (j stop : Nat) (p : Fin 16) (a : Attempt) : Prop :=
  (∀ t ≤ stop, Applied r.state j t →
    let y := r.state t
    KernelRamfs.ResultAt y.cpu.GPR[0].toNat a ∧
    (y.cpu.GPR[0].toInt ≥ 0 → ProcessView.Files.Success (r.state j) y p) ∧
    ((a.op matches .exec ..) → (a.ok = true ↔ y.cpu.GPR[0] = 0))) ∧
  (∀ l ≤ stop, Next r.state p j l →
    ∃ t < l, Applied r.state j t ∧
      ((a.op matches .exec ..) ∧ (r.state t).cpu.GPR[0] = 0 ∨
        (r.state l).cpu.GPR[0] = (r.state t).cpu.GPR[0]))

end ToolIO

def FilesOutsideWorkUnchanged (r : KernelRun) (k n : Nat) : Prop :=
  let m := fsRam r k
  let now := fsRam r (k+n)
  ∀ path, (¬ ∃ parts, path = literal "work" :: parts) → ∀ u,
    (ProcessView.Files.AtPath now path u ↔ ProcessView.Files.AtPath m path u) ∧
    (ProcessView.Files.AtPath m path u →
      ProcessView.Files.generation now u = ProcessView.Files.generation m u ∧
      ProcessView.Files.mode now u = ProcessView.Files.mode m u ∧
      ProcessView.Files.owner now u = ProcessView.Files.owner m u ∧
      ProcessView.Files.contents now u = ProcessView.Files.contents m u)

namespace ToolIO
open ProcessView.Files (Applied File AtPath)
open KernelRamfs (INO_HOST_KEY Slot uid mode inoId contents byte size block pool offset)

/-- Every iovec before the one containing the byte was copied in full, since
sys_writev stops on a partial result. -/
def VectorByte (x : PlatformState) (p : Fin 16) (d : Nat) (b : UInt8) : Prop :=
  ∃ (pre post : List (BitVec 64 × BitVec 64)) (base len : BitVec 64),
    let entries := pre ++ (base,len) :: post
    let start := (pre.map fun pair => pair.2.toNat).sum
    entries.length = x.cpu.GPR[2].toNat ∧ entries.length ≤ 16 ∧
    BytesAt x p x.cpu.GPR[6].toNat (entries.flatMap fun pair =>
      (Kernel.Spec.Elf.littleEndianBytes pair.1.toNat 8).data.toList ++
      (Kernel.Spec.Elf.littleEndianBytes pair.2.toNat 8).data.toList) ∧
    (∀ pair ∈ pre, pair.2.toNat ≤ chunkMax) ∧ start ≤ d ∧ d-start < min len.toNat chunkMax ∧
    Kernel.Spec.PageTable.userMappedByte x.cpu.external (base.toNat + (d-start)) b p

def Written (r : KernelRun) (j t : Nat) (p : Fin 16) (u : Slot) (pos : Nat) (b : UInt8) : Prop :=
  let x := r.state j
  let m := x.cpu.external
  let y := r.state t
  Transport.entered Runtime.large r.state j p ∧ x.cpu.GPR[0].toNat ∈ [1,3] ∧ Applied r.state j t ∧
  y.cpu.GPR[0].toInt > 0 ∧
  ∃ o, File x p x.cpu.GPR[7].toNat o u ∧
    let start := if KernelRamfs.flags m o &&& 0x400 = 0 then offset m o else size m u
    (start ≤ pos ∧ pos - start < y.cpu.GPR[0].toNat ∧
      if x.cpu.GPR[0] = 1 then
        Kernel.Spec.PageTable.userMappedByte m (x.cpu.GPR[6].toNat + (pos-start)) b p
      else VectorByte x p (pos-start) b) ∨
    (size m u ≤ pos ∧ pos < start ∧ b = 0)

def ByteSource (r : KernelRun) (k j : Nat) (u : Slot) (pos : Nat) (b : UInt8) : Prop :=
  ∃ t, k ≤ t ∧ t ≤ j ∧
    (t = k ∨ ∃ h p, k ≤ h ∧ Written r h t p u pos b) ∧
    (∀ l, t ≤ l → l ≤ j →
      let m := fsRam r l
      inoId m u = inoId (fsRam r j) u ∧ pos < size m u ∧ byte m u pos = b) ∧
    ∀ h l p c, t ≤ h → l ≤ j → ¬ Written r h l p u pos c

def RunChild (r : KernelRun) (k h i : Nat) (f : Frame) (a : Tools.Action) (q : Fin 16) : Prop :=
  3 ≤ q.val ∧ ToolsImage r k h q ∧
  ∃ b c, k ≤ b ∧ c < h ∧ Accepted r k b i f a ∧
    Transport.entered Runtime.large r.state b 1 ∧ (r.state b).cpu.GPR[0] = 22 ∧
    Applied r.state b c ∧ (r.state c).cpu.GPR[0].toInt > 0 ∧
    (r.state c).cpu.GPR[0].toNat = (pid r.state c q).toNat ∧
    pid r.state c q = pid r.state h q

inductive ExecFamily (r : KernelRun) (root : Fin 16) (h t : Nat) : Nat → Fin 16 → Prop
  | self {j} : t < j → pid r.state h root = pid r.state j root → ExecFamily r root h t j root
  | fork {i l j : Nat} {parent child : Fin 16} :
      ExecFamily r root h t i parent → Transport.entered Runtime.large r.state i parent →
      (r.state i).cpu.GPR[0] = 22 → Applied r.state i l → l < j →
      (r.state l).cpu.GPR[0].toInt > 0 → 3 ≤ child.val →
      (r.state l).cpu.GPR[0].toNat = (pid r.state l child).toNat →
      pid r.state l child = pid r.state j child → ExecFamily r root h t j child

def ReadCommand (r : KernelRun) (k j : Nat) (p : Fin 16) (u : Slot) : Prop :=
  ∃ i f a h, Accepted r k h i f a ∧
    ((p = 1 ∧ a.tool = .readFile ∧ Current r k j i f ∧
       OpenedAt r k j p (r.state j).cpu.GPR[7].toNat u (Workspace.work a.first) h) ∨
     (a.tool = .run ∧ k ≤ h ∧ ∃ q t, RunChild r k h i f a q ∧
       Transport.entered Runtime.large r.state h q ∧
       Arguments (r.state h) q (.exec Workspace.compiler (Workspace.argv a)) ∧
       Applied r.state h t ∧ (r.state t).cpu.GPR[0] = 0 ∧ ExecFamily r q h t j p))

def ReadBytes (r : KernelRun) (j t : Nat) (p : Fin 16) (o : Fin 128) (u : Slot) : Prop :=
  let x := r.state j
  let m := x.cpu.external
  let count := (r.state t).cpu.GPR[0].toNat
  let start := offset m o
  KernelRamfs.kind m o = 1 ∧
  count = min (min x.cpu.GPR[2].toNat chunkMax) (size m u - start) ∧
  ∀ d < count,
    let pos := start + d
    let b := byte m u pos
    let page := block m u (pos / 4096)
    (page ≠ 0 → ¬ r.world.inPayload 3 (pool (page-1) (pos % 4096))) ∧
    Kernel.Spec.PageTable.userMappedByte (fsRam r t) (x.cpu.GPR[6].toNat + d) b p

def PhysicalReads (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j p o u, k ≤ j → j < k+n → Transport.entered Runtime.large r.state j p →
    (r.state j).cpu.GPR[0] = 0 → File (r.state j) p (r.state j).cpu.GPR[7].toNat o u →
    KernelRamfs.kind (fsRam r j) o = 1 → u ≠ INO_HOST_KEY ∧
    (∀ t ≤ k+n, Applied r.state j t → (r.state t).cpu.GPR[0].toInt ≥ 0 →
      ReadBytes r j t p o u) ∧
    (∀ l ≤ k+n, Next r.state p j l →
      (∃ t < l, Applied r.state j t ∧ (r.state l).cpu.GPR[0] = (r.state t).cpu.GPR[0]) ∧
      ((r.state l).cpu.GPR[0].toInt ≥ 0 → ReadBytes r j l p o u))

def ReadOrigins (r : KernelRun) (k n : Nat) : Prop :=
  ∀ j p o u, k ≤ j → j < k+n → Transport.entered Runtime.large r.state j p →
    (r.state j).cpu.GPR[0] = 0 → File (r.state j) p (r.state j).cpu.GPR[7].toNat o u →
    ReadCommand r k j p u ∧
    ∀ t ≤ k+n, Applied r.state j t → (r.state t).cpu.GPR[0].toInt ≥ 0 →
      ∀ d < (r.state t).cpu.GPR[0].toNat,
        let pos := offset (fsRam r j) o + d
        ByteSource r k j u pos (byte (fsRam r j) u pos)

def KeyAt (r : KernelRun) (t : Nat) : Prop :=
  let x := r.state t
  let m := x.cpu.external
  AtPath m keyPath INO_HOST_KEY ∧ inoId m INO_HOST_KEY = 3 ∧
  uid m INO_HOST_KEY = 0 ∧ mode m INO_HOST_KEY = KernelRamfs.S_IFREG + 0o400 ∧
  contents m INO_HOST_KEY = (r.world.payload 3).data.toList ∧
  (∀ want, 0 < want → KernelRamfs.perm m INO_HOST_KEY KernelRamfs.UID_TOOLS want = false) ∧
  (x.cpu.CPL = 3 →
    (∀ o, KernelRamfs.kind m o = 1 → KernelRamfs.obj m o ≠ INO_HOST_KEY.val) ∧
    ∀ p, Transport.live ProcessView.link x p →
      KernelRamfs.perm m INO_HOST_KEY (KernelRamfs.procUid m p) 4 = false ∧
      KernelRamfs.perm m INO_HOST_KEY (KernelRamfs.procUid m p) 1 = false)

end ToolIO

def WorkspaceCalls (r : KernelRun) (k n : Nat) : Prop :=
  ToolIO.ReadOrigins r k n ∧
  (∀ j p, k ≤ j → j < k+n → Transport.entered Runtime.large r.state j p →
    ToolIO.ToolsImage r k j p → ToolIO.NoNetwork (r.state j) p) ∧
  ∃ s : Workspace.Scenario, s.files = ToolsEffects.manifest.map ToolsEffects.Entry.file ∧
    let model := (Workspace.program s (ToolIO.frames r k n)).filter ToolIO.ModelCall
    ∀ (idx : Nat) j p, (ToolIO.fileCalls r k n)[idx]? = some (j,p) →
      ∃ q a, model[idx]? = some q ∧ q.attempt = some a ∧
        ToolIO.Issued r k j p q ∧ ToolIO.DescriptorOrigin r k j p a.op ∧
        ToolIO.Outcome r j (k+n) p a

def HostSecretIsolated (r : KernelRun) (k n : Nat) : Prop :=
  (∀ pa, r.world.inPayload 3 pa →
    PhysicalMemory.read (fsRam r (k+n)) pa = PhysicalMemory.read r.initial.cpu.external pa) ∧
  ((r.state k).cpu.CPL = 3 → ToolIO.KeyAt r (k+n)) ∧
  ToolIO.PhysicalReads r k n

def ChildConfinement (r : KernelRun) (k n : Nat) : Prop :=
  HostSecretIsolated r k n ∧
  (∀ j (p : Fin 16), k ≤ j → j ≤ k+n → 3 ≤ p.val → User r.state j p →
    Transport.procField ProcessView.link (r.state j) p ProcessView.link.procNetCapOff = 0) ∧
  ∀ j (p : Fin 16), k ≤ j → j < k+n → 3 ≤ p.val →
    Transport.entered Runtime.large r.state j p →
    (((r.state j).cpu.GPR[0] = 34 ∨ (r.state j).cpu.GPR[0] = 35) →
      ∀ l ≤ k+n, Next r.state p j l → (r.state l).cpu.GPR[0] = 0xffffffffffffffff) ∧
    ∀ d, j+d ≤ k+n → (∀ t, j < t → t ≤ j+d → (r.state t).cpu.CPL = 0) →
      FilesOutsideWorkUnchanged r j d

end Harness.Spec.Headline
