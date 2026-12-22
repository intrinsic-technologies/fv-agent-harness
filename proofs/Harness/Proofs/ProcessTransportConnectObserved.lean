import Harness.Proofs.ProcessTransportCursorLift
import Harness.Proofs.ProcessTransportConnectBridge
import Harness.Proofs.ServiceObservableNetworkSetup

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Spec.Deployment (middleWord lastWord routerPrefix)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSecurity (SetupOp slotCpu NetDestination)
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {a i j : Nat} {s t c u : Slot.CPU}

private theorem observedLoad (h : Boundary r i s) (x : Word) (w : Nat) :
    memLoad (Slot.cpu r i).external x w = memLoad s.external x w := by
  apply memLoad_congr
  intro d _
  unfold memByte
  rw [h.bytes]

theorem Boundary.netDestination (h : Boundary r i s) (dest : Secure.Destination s) :
    NetDestination (slotCpu r i) := by
  obtain ⟨⟨mac,src,len,data⟩,first,second,last⟩ := dest
  change NetDestination (Slot.cpu r i)
  unfold NetDestination
  change (∃ bs, _root_.Harness.Spec.ServiceSecurity.ByteSource (Slot.cpu r i) Secure.accessAddr bs ∧
    bs.length = 6 ∧ _root_.Harness.Spec.ServiceSlot.Resident (Slot.cpu r i).external
      (JobChannel.Gate.gpr (Slot.cpu r i) 7) bs) ∧
    memLoad (Slot.cpu r i).external (JobChannel.Gate.gpr (Slot.cpu r i) 7 + 6) 16 = routerPrefix ∧
    memLoad (Slot.cpu r i).external (JobChannel.Gate.gpr (Slot.cpu r i) 7 + 8) 64 = middleWord ∧
    memLoad (Slot.cpu r i).external (JobChannel.Gate.gpr (Slot.cpu r i) 7 + 16) 64 = lastWord
  rw [h.liftGpr 7]
  refine ⟨⟨mac,⟨?_,fun d lt => (h.bytes _).trans (src.data d lt)⟩,len,
    fun d lt => (h.bytes _).trans (data d lt)⟩,
    (observedLoad h _ _).trans first,(observedLoad h _ _).trans second,
    (observedLoad h _ _).trans last⟩
  intro d lt
  have read := h.liftChange.read (src.read d lt)
  exact ⟨read.low,read.mem⟩

theorem Boundary.observedSetup (entry : Boundary r i s) (exit : Boundary r j t)
    (op : SetupOp) (lo : a < i) (lt : i < j)
    (call : serviceUser r (i-1) = true) (ret : serviceUser r (j-1) = true)
    (ip : s.RIP = pcAt op.fn.pc) (args : op.input (slotCpu r i))
    (back : t.RIP = stackTop s) (sp : stackPtr t = stackPtr s + 8)
    (success : op.success (slotCpu r j)) :
    tlsSetupBefore r (j+1) a [op] := by
  have top : stackTop (Slot.cpu r i) = stackTop s := by
    change memLoad (Slot.cpu r i).external (JobChannel.Gate.gpr (Slot.cpu r i) 4) 64 = _
    rw [entry.liftGpr 4]
    exact observedLoad entry _ _
  have before : serviceArrival r (i-1) op.fn.pc = true := by
    apply arrival_iff.mpr
    rw [show i-1+1 = i by omega]
    exact ⟨call,serviceUser_iff.mpr entry.user,entry.agree.regs.rip.symm.trans ip⟩
  refine ⟨i-1,j-1,by omega,by omega,by omega,before,?_⟩
  rw [show i-1+1 = i by omega,show j-1+1 = j by omega]
  refine ⟨args,ret,serviceUser_iff.mpr exit.user,
    exit.agree.regs.rip.symm.trans (back.trans top.symm),?_,success,trivial⟩
  change JobChannel.Gate.gpr (Slot.cpu r j) 4 = JobChannel.Gate.gpr (Slot.cpu r i) 4 + 8
  rw [exit.liftGpr 4,entry.liftGpr 4]
  exact sp

theorem Boundary.observedNetwork {bs : Bytes} (entry : Boundary r i s) (exit : Boundary r j t)
    (lo : a < i) (lt : i < j)
    (call : serviceUser r (i-1) = true) (ret : serviceUser r (j-1) = true)
    (args : Secure.Retry.SetupEntry s bs) (back : SetupResult s t) :
    tlsSetupBefore r (j+1) a [.network] :=
  entry.observedSetup exit .network lo lt call ret args.frame.rip
    (entry.netDestination args.dest) back.rip back.sp trivial

theorem Boundary.observedConnect {cfg : FilterConfig} {z : Socket}
    (entry : Boundary r i s) (exit : Boundary r j t) (lo : a < i) (lt : i < j)
    (call : serviceUser r (i-1) = true) (ret : serviceUser r (j-1) = true)
    (args : ConnectEntry c u s cfg z) (back : DirectBack s t 0x1568) (ok : JobChannel.Gate.gpr t 0 = 0) :
    tlsSetupBefore r (j+1) a [.connect] := by
  refine entry.observedSetup exit .connect lo lt call ret args.stack.frame.rip ?_
    (back.rip.trans args.stack.frame.bank.top.symm) back.sp ?_
  · change JobChannel.Gate.gpr (Slot.cpu r i) 7 = 10000
    exact (entry.liftGpr 7).trans args.timeout
  · change dword (Slot.cpu r j) 0 = 0
    exact congrArg (fun x : Word => x.setWidth 32) ((exit.liftGpr 0).trans ok)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
