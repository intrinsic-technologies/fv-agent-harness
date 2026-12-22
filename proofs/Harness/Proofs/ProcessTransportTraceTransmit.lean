import Harness.Proofs.ProcessTransportTraceIdle
import Harness.Proofs.ProcessServiceCallsDispatch
import Harness.Proofs.ProcessServiceCallsClockDepth

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Platform
open _root_.Harness.Proofs.ServiceObservable (TlsHelperPC)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k i j l t : Nat} {s : Slot.CPU}

private theorem resume (before : Boundary r j s) (ready : ReadyToStep s)
    (back : Resumed r j l) (live : BoundaryBacked 0 (r.state l)) (number : nr r.state j = 34) :
    ∃ b, SlotReturn 0 r.state j l s b 0 0 := by
  refine resumeBounded before.agree ready before.mapped live back.restore
    (by rw [number]; decide) (fun _ bad => False.elim (Nat.not_lt_zero _ bad)) ?_
  intro ptr
  unfold ProcessView.nr at number
  simp [ProcessView.output,number]

theorem transmit {top : Nat} (run : ServiceTrace.Run r k t) (ki : k ≤ i) (it : i ≤ t)
    (before : Boundary r i s) (pos : Http.Cpu.At s 0xef3) (num : gpr s 0 = 34)
    (upper : (stackPtr s).toNat ≤ top) :
    Runs r k i t top fun l =>
      i < l ∧ ∃ b, Boundary r l b ∧ (physicalEnv r k t).syscall s b ∧
        ReadyToStep b ∧ b.RIP = pcAt 0xef5 ∧ stackPtr b = stackPtr s ∧
        Kept s b ∧ Binary.Change s b 0 0 := by
  have obs := ServiceTrace.dispatch run.horizon run.view run.dispatch
    (codeAt pos Ops.pinnedef3) ki it before
  have dst : ServiceTrace.Destinations s := by
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · exact ((by decide : (34 : CoreTransfer.Word) ≠ 0) (num.symm.trans h)).elim
    · exact ((by decide : (34 : CoreTransfer.Word) ≠ 32) (num.symm.trans h)).elim
    · rcases h with bad | bad
      · exact ((by decide : (34 : CoreTransfer.Word) ≠ 33) (num.symm.trans bad)).elim
      · exact ((by decide : (34 : CoreTransfer.Word) ≠ 35) (num.symm.trans bad)).elim
  have allowed : (gpr s 0).toNat ∈ [32,33,34,35] := by rw [num]; decide
  have pc : TlsHelperPC s.RIP := by rw [pos.ip]; unfold TlsHelperPC; decide
  have low : s.RIP.toNat < 0x100004c6e := by
    rw [pos.ip]
    decide
  rcases obs.helperDepth (top := top) (limit := top) (k := k) dst allowed pc
      (ServiceTrace.transmitHeap num) low (ServiceTrace.transmitOutput num) upper with cut |
      ⟨l,il,lt,steps,j,ij,jl,here,entry,ret,_,sources,bound,above⟩
  · exact .inl cut
  have live : BoundaryBacked 0 (r.state l) :=
    run.view.backed 0 l (by omega) (by omega) ret.next.stop
  obtain ⟨b,back⟩ := resume here pos.ready ret live (here.number (i := 34) num)
  have after := ret.boundary run.view (Nat.le_trans ki ij) lt back
  have edge : (physicalEnv r k t).syscall s b :=
    ⟨j,l,Nat.le_trans ki ij,lt,here,entry.call,ret.next,after⟩
  have clean : CleanLow r i l := by
    intro m im ml user
    rw [sources m im ml user,pos.ip]
    decide
  exact .inr ⟨l,il,lt,⟨steps,clean,bound,above⟩,Nat.lt_of_le_of_lt ij jl,b,after,edge,back.ready,
    by rw [back.ip,entry.pc,pos.ip]; rfl,back.sp,back.saved,back.delta⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
