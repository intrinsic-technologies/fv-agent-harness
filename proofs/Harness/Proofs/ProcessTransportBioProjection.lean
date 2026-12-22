import Harness.Proofs.ProcessTransportBioOffer
import Harness.Proofs.ProcessTransportCursorPreserve

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSecurity (SlotReadable)
open Kernel.Spec.Machine (gpr)
open _root_.Harness.Spec.ServiceSlot (SlotCPU)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem SendRoute.preserve {σ : Type} [PhysicalMemory σ] {s t : X86.State σ}
    {cfg : FilterConfig} (h : SendRoute s cfg) (same : SameTransport s t) : SendRoute t cfg :=
  ⟨h.next.kept (n := 6) (Nat.le_refl _) (fun _ lt =>
      same _ ((show OwnedSpan (config+6) 6 by decide).byte lt)),
    h.nic.kept (n := 6) (Nat.le_refl _) (fun _ lt =>
      same _ ((show OwnedSpan config 6 by decide).byte lt)),
    (same.load (config+12) 32 (by decide)).trans h.src,
    (same.load (config+16) 32 (by decide)).trans h.dst,
    (same.load (config+20) 16 (by decide)).trans h.port⟩

namespace Bio
variable {s t entry : SlotCPU} {x : Word} {n : Nat} {bs : Bytes}

structure Projection (s t : SlotCPU) : Prop where
  rip : s.RIP = t.RIP
  regs : ∀ i : BitVec 5, i < 16 → gpr s i = gpr t i
  bytes : ∀ x : Word, PhysicalMemory.read s.external x = PhysicalMemory.read t.external x

theorem Projection.transport (h : Projection s t) : SameTransport s t :=
  fun x _ => (h.bytes x).symm

theorem Projection.sp (h : Projection s t) : Kernel.Spec.Machine.stackPtr s = Kernel.Spec.Machine.stackPtr t :=
  h.regs 4 (by decide)

theorem Projection.top (h : Projection s t) : Kernel.Spec.Machine.stackTop s = Kernel.Spec.Machine.stackTop t := by
  unfold Kernel.Spec.Machine.stackTop
  rw [h.sp]
  apply memLoad_congr
  intro i _
  unfold memByte
  rw [h.bytes]

theorem Projection.read (h : Projection s t) (a : SlotReadable s x n) :
    SlotReadable t x n :=
  ⟨a.1,a.2.1,fun i lt => (congrArg Option.isSome (h.bytes (x + BitVec.ofNat 64 i))).symm.trans (a.2.2 i lt)⟩

theorem Projection.source (h : Projection s t)
    (a : _root_.Harness.Spec.ServiceSecurity.ByteSource s x bs) :
    _root_.Harness.Spec.ServiceSecurity.ByteSource t x bs :=
  ⟨fun i lt => h.read (a.read i lt),fun i lt => (h.bytes _).symm.trans (a.data i lt)⟩

theorem Projection.arguments (h : Projection s t) (args : bioArguments entry s) :
    bioArguments entry t := by
  intro ip
  have atSource := args (by rw [h.rip]; exact ip)
  obtain ⟨context,rd,code,miss,lo,hi,area,send,recv⟩ := atSource
  simp only [← h.regs 6 (by decide),← h.regs 2 (by decide),← h.regs 7 (by decide),
    ← h.rip,← h.sp,← h.top]
  refine ⟨context,h.read rd,code,miss,lo,hi,area,?_,?_⟩
  · intro hit
    obtain ⟨bs,data,len⟩ := send hit
    exact ⟨bs,h.source data,len⟩
  · intro hit
    have a := recv hit
    exact ⟨a.start,a.bound,fun i lt => h.read (a.bytes i lt)⟩

end Bio
end JobChannel.HTTPS.Agent.ServiceElf.Transport
