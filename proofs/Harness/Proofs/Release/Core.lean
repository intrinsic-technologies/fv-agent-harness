import Harness.Proofs.BootLayout
import Harness.Proofs.RamfsWiring
import Harness.Proofs.SyscallRules
import Harness.Proofs.IrqPhysicalDispatch
import Harness.Proofs.Release.Unified
import Harness.Proofs.RamfsModel
import Harness.Proofs.ToolsElfInvoke
import Harness.Proofs.ToolsRun
import Harness.Proofs.NicAdminBridge
import Harness.Proofs.IrqCoreRF
import Harness.Proofs.IrqBootExec
import Harness.Proofs.IrqReleaseBoot
import Harness.Proofs.IrqBootLinks
import Harness.Proofs.IrqReleasePoll
import Harness.Proofs.IrqReleaseCopies
import Harness.Proofs.IrqReleasePipes
import Harness.Proofs.IrqReleaseReplay
import Harness.Proofs.ToolsSharedRun

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.Release

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Low Low.Loop Low.Channel Unified
open Low.Sched (M D R)
open Low.Direct (Flow StackPart Protected)

variable {r : KernelRun} {k l depth : Nat} {root ret sp : Word} {s : Fin 16}

section Storage
open Ramfs
open _root_.JobChannel.Harness (chunkMax)
open _root_.JobChannel.Harness.Workspace (fragment slice applyEdit)

structure StorageRefinement (r : KernelRun) : Prop where
  read : ∀ {k : Nat} {root ret off len : Word} {i : Fin 256} {io : KernelBuffer}
    (_h : Entering r k root 0x203380 ret 7)
    (_space : Space (r.state k).cpu.external (reg (stage r k) 4) 9)
    (_res : Resident (r.state k).cpu.external) (_map : Direct.Mapped r k root)
    (_poolOk : ReadPool (r.state k).cpu.external) (_inv : RamfsInvariants (r.state k).cpu.external)
    (_arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val) (_si : reg (stage r k) 6 = off)
    (_dx : reg (stage r k) 2 = io.base) (_cx : reg (stage r k) 1 = len)
    (_area : Clearable (r.state k).cpu.external io.base
      (readLen (r.state k).cpu.external i off.toNat len.toNat)),
    let n := readLen (r.state k).cpu.external i off.toNat len.toNat
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) (num n)
        (BufferMask io (reg (stage r k) 4) 0 n) ∧
      buffer (r.state t).cpu.external io.byte n =
        slice (inodeBytes (r.state k).cpu.external i) off.toNat len.toNat ∧
      RamfsInvariants (r.state t).cpu.external
  write : ∀ {k off n : Nat} {root ret : Word} {i : Fin 256} {io : KernelBuffer}
    (_h : Entering r k root 0x203470 ret 15)
    (_space : Space (r.state k).cpu.external (reg (stage r k) 4) 17)
    (_live : Resident (r.state k).cpu.external) (_tables : LiveTables (r.state k).cpu.external)
    (_map : Direct.Mapped r k root) (_buf : Clearable (r.state k).cpu.external io.base n)
    (_arg : lo (stage r k) 7 = BitVec.ofNat 32 i.val)
    (_si : reg (stage r k) 6 = num off) (_dx : reg (stage r k) 2 = io.base)
    (_cx : reg (stage r k) 1 = num n) (_pos : 0 < n)
    (_spec : CanWrite (r.state k).cpu.external i off n) (_cap : n ≤ chunkMax)
    (files : Harness.Workspace.Store) (id : Harness.Workspace.Inode)
    (_atId : files id = inodeBytes (r.state k).cpu.external i),
    let data := buffer (r.state k).cpu.external io.byte n
    ∃ t done, KernelWrite io r k t root ret i off n done ∧
      RamfsInvariants (r.state t).cpu.external ∧
      inodeBytes (r.state t).cpu.external i = (if done = 0 then files id
        else applyEdit files (.patch id off (fragment data done)) id) ∧
      ∀ q, q ≠ i → inodeBytes (r.state t).cpu.external q = inodeBytes (r.state k).cpu.external q

theorem storageRefinement (o : Ordinary r) : StorageRefinement r := by
  constructor
  · intro k root ret off len i io h space res map pool inv arg si dx cx area
    exact Ramfs.ramfsRead_refines_read (io := io) o h space res map pool inv arg si dx cx area
  · intro k off n root ret i io h space live tables map buf arg si dx cx pos spec cap files id eq
    exact Ramfs.ramfsWrite_refines_patch (io := io) o h space live tables map buf arg si dx cx
      pos spec cap files id eq
end Storage

section BinaryTools
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Controller (word ReplyHead)
open _root_.JobChannel.Harness (Frame Outcome)
open _root_.JobChannel.Harness.Workspace (Attempt Choices)
open _root_.JobChannel.Harness.Tools (Action)
open ToolsElf ToolsEffects

structure CompiledTools : Prop where
  turn : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ]
    {r : ReplyHead} {args : List UInt8} {c : Choices}
    {head gate result : X86.State σ} {reads unread unsent : List Outcome}
    (_h : Turn r args c head gate result reads unread unsent)
    (i k : Nat) (tail : List UInt8),
    let f : Frame := ⟨r.tag,args⟩
    let reply := Harness.Workspace.reply f c
    f.ok .command ∧
    (∃ t, Cursor ToolsElf.inputCode head t 0x10a ∧ gpr t 15 = word args.length) ∧
    Harness.drain .command (k+1) (r.bytes ++ args ++ tail) = f :: Harness.drain .command k tail ∧
    (∀ g : Frame, ∀ rest, g.ok .command → r.bytes ++ args ++ tail = g.bytes ++ rest →
      f = g ∧ tail = rest) ∧
    Resident gate.external 0x10001c0d0 args ∧ Selection gate f ∧
    (Harness.Tools.prepare f = none → Harness.Workspace.effects i f c = [] ∧
      reply = ⟨0x81,Harness.literal "tools: invalid arguments or path denied"⟩) ∧
    (∃ t, LocalPath ToolsElf.outputCode result t ∧ t.RIP = pcAt 0x224 ∧
      Resident t.external (headerAddr result) reply.header) ∧
    Harness.send reply c.outcomes = ⟨reply.bytes,[],.complete,unsent⟩ ∧
    observed i f (Harness.Tools.prepare f) c = Harness.Workspace.block i f c
  workspace : ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [StackModel σ]
    {wide : 0x100100000 ≤ memoryLimit σ} {q : Resources} {initial xs : List Nat} {s : X86.State σ}
    (_p : ToolsEffects.Prefix wide initial q s xs) (_atCall : AtSyscall s),
    Permitted q (gpr s 0) (gpr s 7) (gpr s 6) (gpr s 2) (gpr s 10) ∧
    gpr s 0 ∈ calls ∧ gpr s 0 ≠ 34 ∧ gpr s 0 ≠ 35 ∧
    DescriptorOK q (gpr s 0) (gpr s 7) (gpr s 6) ∧
    (Buffers s → PathDiscipline s) ∧
    Schedule initial (indexOfPc s.RIP :: xs) (following (indexOfPc s.RIP)) ∧
    (∀ a : Action, initial = [firstSite a.tool] → ∀ c : Choices,
      directCalls a c = Harness.Workspace.invoke a c ∧
      ∃ k, opTrace a c.chunks (indexOfPc s.RIP :: xs) <+:
        (Harness.Workspace.invoke a {chunks := c.chunks, reads := k}).map Attempt.op) ∧
    (∀ choices, setup choices = Harness.Workspace.startup {files := manifest.map Entry.file, setup := choices})

theorem compiledTools : CompiledTools := by
  constructor
  · intro σ mem b tr ev model data sep r args c head gate result reads unread unsent h i k tail
    exact ToolsElf.toolsElf_turn_refines_dispatch h i k tail
  · intro σ mem b tr ev model data stack wide q initial xs s h atCall
    exact ToolsEffects.toolsEffects_refines_workspace h atCall
end BinaryTools

structure CallbackRefinement (r : KernelRun) : Prop where
  permission : ∀ {k root ret}, Entering r k root 0x203250 ret 1 →
    ∀ i : Fin 256, R r k 7 = RamfsMut.node i → RamfsMut.Tables (M r k) →
      RamfsMut.RamfsPermCb r k (k+14) root ret (R r k 4) i
  mutation : ∀ {root}, MutationAccess r root → RamfsMut.OpenABI r root ∧ RamfsMut.ChildrenABI r root
  resolve : ∀ {root depth}, ExecPathAccess r root depth → ResolveExecCb r root depth
  fileRead : ∀ {root depth file}, ReadAccess r root depth file → ElfExec.RamfsReadCb r root depth file
  unmap : ∀ {root}, UnmapAccess r root → ElfExec.UnmapAllCb r root
  mapPage : ∀ {root}, PageAccess r root → ElfExec.UserMapPageCb r root
  reset : ∀ {root}, ResetAccess r root → ElfExec.ProcResetCb r root
  execute : ∀ {root depth}, ExecInputs r root depth → ExecCallbacks r root depth
  fromMemory : WiredFromMemory r
  bootReset : ∀ {file : ElfExec.FileData} {k root s depth}, BootReset.Site r k root s →
    UnmapAccess r root → ReadAccess r root depth file → PageAccess r root →
    BootReset.Frame r (k+4) root s →
    ElfExec.CommitAccess (ElfExec.commitFrame r (k+4) root s) depth file →
    ∃ l, BootReset.Result r k l root s

theorem callbackRefinement (o : Ordinary r) : CallbackRefinement r := by
  constructor
  · intro k root ret e i arg t; exact ramfsPermCb o e i arg t
  · intro root a; exact mutationCallbacks o a
  · intro root depth a; exact resolveExecCb o a
  · intro root depth file a; exact ramfsReadCb o a
  · intro root a; exact unmapAllCb o a
  · intro root a; exact userMapPageCb o a
  · intro root a; exact procResetCb o a
  · intro root depth a; exact wiredExecCallbacks o a
  · exact wiredExecFromMemory o
  · intro file k root s depth site unmap read maps frame g
    exact bootRolesReset o site unmap read maps frame g

section Network
open Kernel.Spec.PacketFilter (FilterConfig)

structure NetworkRefinement (r : KernelRun) : Prop where
  policy : ∀ {root cfg}, NetworkAccess r root cfg →
    NicSys.EthFilterCb r root cfg ∧ NicSys.TxBudgetCb r root ∧
    NicSys.CompleteTxCb r root ∧ NicSys.EthIngressCb r root cfg
  tx : ∀ {k : Nat} {root sp ret buf len : Word} {slot : Fin 16} {cfg : FilterConfig},
    NetworkAccess r root cfg → NicSys.Runtime r root → Reached r k root 0x2094b0 →
    NicSys.Caller r k sp ret → stackFloor + 0x100 ≤ sp.toNat → NicSys.Args r k (Roles.procAddr slot) buf len →
    ∀ cp : NicSys.CopyDmaCb r root, ∃ l, NicSys.Returned r k l root sp ret (R r l 0) (NicSys.All sp) ∧
      NicSys.TxAnswer r k l root sp ret slot buf len cp cfg
  rx : ∀ {k : Nat} {root sp ret buf len : Word} {slot : Fin 16} {cfg : FilterConfig},
    NetworkAccess r root cfg → NicSys.Runtime r root → Reached r k root 0x2096d0 →
    NicSys.Caller r k sp ret → stackFloor + 0x100 ≤ sp.toNat → NicSys.Args r k (Roles.procAddr slot) buf len →
    ∀ cp : NicSys.CopyDmaCb r root, ∃ l, NicSys.Returned r k l root sp ret (R r l 0) (NicSys.All sp) ∧
      NicSys.RxAnswer r k l root sp slot buf len cp cfg

theorem networkRefinement (o : Ordinary r) : NetworkRefinement r := by
  constructor
  · intro root cfg a; exact networkCallbacks o a
  · intro k root sp ret buf len slot cfg a env h caller deep args cp
    exact sysNetTx o a env h caller deep args cp
  · intro k root sp ret buf len slot cfg a env h caller deep args cp
    exact sysNetRx o a env h caller deep args cp
end Network

open _root_.JobChannel.Harness KernelRamfs
open Disclosure hiding sent
open JobChannel.Direct (counted distance)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {ρ σ : Type} {d : Device.Driver σ} {tls : Engine ρ AppInput}
  {z : ρ} {x : Session} {log : Pipes.Tape} {w : WorkspaceRun}

def FrameOrigins (x : Session) (w : WorkspaceRun) :=
  ∀ i frame, (commandsAt x.run x.start x.steps w.fuel)[i]? = some frame →
    ∃ call, CameFrom x.run x.start x.steps x.app w.server i call ∧ call.frame = frame

theorem framesOfOrigins
    (a : ToolOrigins x.run x.start x.steps x.app w.server w.init w.scenario w.fuel w.stop) :
    FrameOrigins x w := by
  obtain ⟨cs,_,eq,_,origin⟩ := a.ordered
  intro i frame hi
  rw [eq,List.getElem?_map] at hi
  cases e : cs[i]? with
  | none => rw [e] at hi; cases hi
  | some c =>
    rw [e] at hi
    exact ⟨c,origin i c e,Option.some.inj hi⟩

section Interruptible

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 180000000

derive_irq storageRefinement, callbackRefinement, networkRefinement, bootRolesReset
derive_irq StorageRefinement.read, StorageRefinement.write, CallbackRefinement.fromMemory,
  CallbackRefinement.execute, CallbackRefinement.bootReset, CallbackRefinement.reset,
  CallbackRefinement.resolve, CallbackRefinement.fileRead, CallbackRefinement.unmap,
  CallbackRefinement.mapPage, CallbackRefinement.permission, CallbackRefinement.mutation,
  NetworkRefinement.policy, NetworkRefinement.tx, NetworkRefinement.rx

variable {v : Irq.View} {n : Nat}

structure ScheduledBoot (v : Irq.View) (k : Nat) : Prop where
  logical : Irq.Release.BootLayout v k
  layout : PhysicalBootLayout v.real (v.cut k)
  disk : BootDisk (M v.real (v.cut k))
  exec : Irq.Release.BootExec v k
  physicalExec : PhysicalExec v k
  fromStores : PhysicalExecFromStores v k
  reset : PhysicalBootReset v
  stores : ∀ {root}, PhysicalLinkHistory v k root →
    Irq.Low.Channel.ValidRamfsLinks v root ∧ PhysicalLinks v root ∧
    ∀ {depth}, 5 ≤ depth → Irq.Low.Channel.OfilePutNonPipe v root depth
  links : ∀ {root}, Irq.Release.LinkHistory v k root →
    Irq.Low.Channel.ValidRamfsLinks v root ∧ PhysicalLinks v root ∧
    ∀ {depth}, 5 ≤ depth → Irq.Low.Channel.OfilePutNonPipe v root depth

end Interruptible

set_option pp.proofs true

end JobChannel.HTTPS.Agent.Release
