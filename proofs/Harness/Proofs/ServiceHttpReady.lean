import Harness.Proofs.ServiceHttpBegin
import Harness.Proofs.ServiceHttpTrace
import Harness.Proofs.ServiceHttpPending
import Harness.Proofs.ServiceSecureSetup
import Harness.Proofs.ServiceSecureWallStack

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Point Environment StartAccess MbedTlsContract NetTransportContract globalEnd)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {key body : Bytes}
    {ra : Word} {lo hi i j : Nat} {env : Environment σ} {value : Clock.Reading}

theorem StackArea.move (h : StackArea s lo hi) (ch : Binary.Change s t i j) :
    StackArea t lo hi := by
  intro x n size l r
  obtain ⟨read,write⟩ := h x n size l r
  exact ⟨ch.read read,ch.write write⟩

structure LineSpace (s : X86.State σ) : Prop where
  block : BlockSpace s
  metaRead : DataReadable s metaPtr 4
  metaWrite : DataWritable s metaPtr 4
  line : WritableRange s lineBuf 8193
  read : ∀ i, i < 8193 → DataReadable s (bump lineBuf i) 1

theorem LineSpace.move (p : LineSpace s) (ch : Binary.Change s t i j) : LineSpace t :=
  ⟨p.block.move ch,ch.read p.metaRead,ch.write p.metaWrite,p.line.move ch,
    fun k lt => ch.read (p.read k lt)⟩

structure ParserAccess (s : X86.State σ) : Prop where
  space : LineSpace s
  output : WritableRange s rawPtr bodyMax
  atZero : current s = 0
  endZero : blockEnd s = 0
  metaZero : memLoad s.external metaPtr 32 = 0

structure PostReady (s : X86.State σ) (ra : Word) (key body : Bytes) : Prop where
  input : PostInput s ra key body
  limit : ra.toNat < memoryLimit σ
  start : StartAccess s
  stack : StackArea s ((stackPtr s).toNat-1768) (stackPtr s).toNat
  parser : ParserAccess s

theorem postReady (h : Saved s 0x1a82 6 [ra]) (limit : ra.toNat < memoryLimit σ)
    (high : globalEnd ≤ lo) (space : lo + 1768 ≤ (stackPtr s).toNat)
    (top : (stackPtr s).toNat ≤ hi) (a : StackArea s lo hi) (tls : Secure.Access s)
    (input : WritableRange s inBuf 16396) (start : StartAccess s) (parser : ParserAccess s)
    (data : KeyAt s key) (wire : BodyAt s (gpr s 6) body)
    (access : gpr s 7 = accessPtr) (output : gpr s 1 = rawPtr)
    (count : (dword s 2).toNat = body.length) : PostReady s ra key body :=
  ⟨fullInput h high space top a tls input parser.space.line start.policy data wire access output count,
    limit,start,fun x n size left right => a x n size (by omega) (by omega),parser⟩

structure StartEntry (root u : X86.State σ) (ra : Word) (key body : Bytes) : Prop where
  path : Walk root u
  frame : ∃ a, BeforeHeader root a ra 0x1af0 key body ∧ Called a a u 0x1af0 0x1325 0x1af5
  point : Point u 0x1325 17 [pcAt 0x1af5]
  arg : gpr u 7 = Secure.accessAddr
  access : StartAccess u
  room : WritableRange u (stackPtr u - 72) 6
  change : Binary.Change root u (stackPtr u).toNat (stackPtr root).toNat

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
