import Harness.Proofs.ProcessTransportPollTraceWalk
import Harness.Proofs.LibFieldsDest
import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.ProcessServiceCallsDispatch
import Harness.Proofs.ProcessServiceCallsHelper
import Harness.Proofs.ProcessTransportPollReceive
import Harness.Proofs.ProcessTransportCursorNetwork

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Platform
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut)
open _root_.Harness.Proofs.ServiceObservable (TlsHelperPC)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k i t n : Nat} {s a : Slot.CPU} {vs : List CoreTransfer.Word}

theorem RxIssue.destinations (h : RxIssue s a n vs) : ServiceTrace.Destinations a := by
  refine ⟨fun bad => ?_,fun bad => ?_,fun _ => ?_⟩
  · exact ((by decide : (35 : CoreTransfer.Word) ≠ 0) (h.number.symm.trans bad)).elim
  · exact ((by decide : (35 : CoreTransfer.Word) ≠ 32) (h.number.symm.trans bad)).elim
  · rw [h.buffer,h.length]
    change ServiceTrace.Output Global.rxf 2048
    refine ⟨(show Slot.Area Global.rxf 2048 from .inl ⟨by decide,by decide⟩).span,
      ?_,by decide,.inl (by decide)⟩
    unfold Code.apart
    decide

theorem RxIssue.heap (h : RxIssue s a n vs) {j : Nat} (before : Boundary r j a) :
    LibFields.HeapIssue r j := by
  apply LibFields.HeapIssue.outside before
  refine ⟨fun bad => ?_,fun bad => ?_,fun _ => .inl ?_⟩
  · exact ((by decide : (35 : CoreTransfer.Word) ≠ 0) (h.number.symm.trans bad)).elim
  · exact ((by decide : (35 : CoreTransfer.Word) ≠ 32) (h.number.symm.trans bad)).elim
  · change (gpr a 7).toNat + (gpr a 6).toNat ≤ 0x100060130
    rw [h.buffer,h.length]
    decide

theorem RxIssue.trace {top : Nat} (h : RxIssue s a n vs) (run : ServiceTrace.Run r k t)
    (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i a)
    (below : Global.rxf.toNat + 2048 ≤ top) :
    Trace.Guarded r k i t top fun l =>
      i < l ∧ ∃ b, Boundary r l b ∧ (physicalEnv r k t).syscall a b ∧
        ReadyToStep b ∧ b.RIP = pcAt 0xef5 ∧ stackPtr b = stackPtr a ∧ Kept a b ∧
        Binary.Change a b (gpr a 7).toNat ((gpr a 7).toNat + (gpr a 6).toNat) := by
  have pos : Http.Cpu.At a 0xef3 :=
    ⟨h.frame.mapped,h.frame.ready,h.frame.wide,h.frame.rip⟩
  have pc : TlsHelperPC a.RIP := by
    rw [pos.ip]
    unfold TlsHelperPC
    decide
  have low : a.RIP.toNat < 0x100004c6e := by rw [pos.ip]; decide
  have num : (gpr a 0).toNat ∈ [32,33,34,35] := by rw [h.number]; decide
  have observed := ServiceTrace.dispatch run.horizon run.view run.dispatch
    (codeAt pos Ops.pinnedef3) ki it before
  have output : LibFields.Destination a (fun ptr len => 0 < len → ptr.toNat + len ≤ top) := by
    refine ⟨fun bad => ?_,fun bad => ?_,fun _ _ => ?_⟩
    · exact ((by decide : (35 : CoreTransfer.Word) ≠ 0) (h.number.symm.trans bad)).elim
    · exact ((by decide : (35 : CoreTransfer.Word) ≠ 32) (h.number.symm.trans bad)).elim
    · change (gpr a 7).toNat + (gpr a 6).toNat ≤ top
      rw [h.buffer,h.length]
      exact below
  rcases observed.helperStack (top := top) (k := k) h.destinations num pc
      (fun _ _ _ atIssue => h.heap atIssue) low output with cut |
      ⟨l,il,lt,steps,j,ij,jl,here,entry,ret,_,sites,above⟩
  · exact .inl cut
  have live : BoundaryBacked 0 (r.state l) :=
    run.view.backed 0 l (by omega) (by omega) ret.next.stop
  have span := (h.destinations.2.2 (.inr h.number)).1
  obtain ⟨b,back⟩ := resumeReceive here.agree pos.ready here.mapped live ret.restore h.number span
  have after := ret.boundary run.view (Nat.le_trans ki ij) lt back
  have reply : (physicalEnv r k t).syscall a b :=
    ⟨j,l,Nat.le_trans ki ij,lt,here,entry.call,ret.next,after⟩
  have clean : CleanLow r i l := by
    intro m im ml user
    rw [sites m im ml user,pos.ip]
    decide
  exact .inr ⟨l,il,lt,steps,clean,above,Nat.lt_of_le_of_lt ij jl,b,after,reply,back.ready,
    by rw [back.ip,entry.pc,pos.ip]; rfl,back.sp,back.saved,back.delta⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
