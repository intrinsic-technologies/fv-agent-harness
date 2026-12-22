import Harness.Proofs.ProcessTransportBioStore
import Harness.Proofs.ProcessTransportBioGate
import Harness.Proofs.ProcessTransportCursorOffers
import Harness.Proofs.ProcessTransportCursorDead
import Harness.Proofs.ProcessTransportRecvFrame
import Harness.Proofs.Headline.TransportTracked

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
local notation "Fr" => Launch.Machine.Frame

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t : X86.State σ} {cfg : FilterConfig} {z : Socket} {peer : Peer}
    {bs rest : Bytes}

structure Offered (s : X86.State σ) (bs : Bytes) : Prop where
  frame : Fr s 0x1630 47 [stackTop s]
  limit : (stackTop s).toNat < memoryLimit σ
  safe : SafeReturn (stackTop s)
  data : Source s (stackPtr s).toNat (gpr s 6) bs
  length : (gpr s 2).toNat = bs.length

theorem Offered.start (h : Offered s bs) (m : GlobalAccess s)
    (sock : SocketAt s z) (link : PeerAt s peer) (route : SendRoute s cfg)
    (reach : Reach cfg z) (online : z.phase = .online) (empty : z.q.pending = []) :
    Sending s cfg (offer z bs) peer (stackPtr s).toNat (gpr s 6) bs [] 0 :=
  ⟨Pending.fresh reach online reach.tracked.valid.1 empty bs,m,sock.observed bs,link,route,h.data⟩

theorem Offered.retry (h : Offered s bs) (m : GlobalAccess s)
    (sock : SocketAt s z) (link : PeerAt s peer) (route : SendRoute s cfg)
    (first : Pending cfg z bs [] 0) :
    Sending s cfg (offer z bs) peer (stackPtr s).toNat (gpr s 6) bs bs 0 :=
  ⟨first.retry,m,sock.observed bs,link,route,h.data⟩

theorem Offered.preserve (h : Offered s bs)
    (state : Sending s cfg z peer (stackPtr s).toNat (gpr s 6) bs rest 0)
    (d : Binary.Change s t ((stackPtr s).toNat - 72) (stackPtr s).toNat) :
    Sending t cfg z peer (stackPtr s).toNat (gpr s 6) bs rest 0 :=
  state.scratch d (by have := stackBound h.frame; omega) (Nat.le_refl _)

end

theorem Offered.ofArgs {a entry : Slot.CPU} {bs : Bytes}
    (args : bioArguments entry a) (here : Http.Cpu.At a 0x1630)
    (live : Slot.Backed a.external.ram)
    (source : _root_.Harness.Spec.ServiceSecurity.ByteSource a (gpr a 6) bs)
    (len : bs.length = (gpr a 2).toNat) : Offered a bs := by
  obtain ⟨frame,code⟩ := callbackFrame (i := 0x1630) (n := 47) args (.inl rfl) here live (by decide)
  obtain ⟨bound,safe,_⟩ := libraryReturn code
  obtain ⟨_,_,_,_,lo,_,area,_⟩ := args (.inl here.ip)
  have input : Binary.ByteSource a (gpr a 6) bs := by
    refine ⟨?_,source.data⟩
    intro j lt
    have rd := source.read j lt
    exact (Slot3.perms rd.2 rd.1).1
  refine ⟨frame,bound,safe,?_,len.symm⟩
  change 0x103ef1000 + 376 ≤ (stackPtr a).toNat at lo
  rcases area with ⟨low,high⟩ | ⟨low,high⟩
  · change (gpr a 6).toNat + (gpr a 2).toNat ≤ Secure.connectedAddr.toNat at high
    rw [← len] at high
    exact ⟨input,low,Nat.lt_of_le_of_lt high (by decide),.inl high⟩
  · change (stackPtr a).toNat + 8 ≤ (gpr a 6).toNat at low
    change (gpr a 6).toNat + (gpr a 2).toNat ≤ (stackPtr entry).toNat at high
    rw [← len] at high
    exact ⟨input,Nat.le_trans (by decide : Secure.arenaAddr.toNat ≤ 0x103ef1000) (by omega),
      Nat.lt_of_le_of_lt high (stackPtr entry).isLt,.inr (by omega)⟩

theorem Offered.observed {r : KernelRun} {i : Nat} {entry : Slot.CPU}
    (arrive : callbackEntry r i = true)
    (args : bioArguments entry (slotCpu r (i+1)))
    (here : Http.Cpu.At (slotCpu r (i+1)) 0x1630)
    (live : Slot.Backed (slotCpu r (i+1)).external.ram) :
    Offered (slotCpu r (i+1)) (callbackData r i) := by
  obtain ⟨src,len⟩ := callbackSource arrive args
  exact .ofArgs args here live src len

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
