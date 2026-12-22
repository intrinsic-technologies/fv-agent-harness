import Harness.Proofs.ProcessTransportInitCaller
import Harness.Proofs.ProcessServiceCallsStages

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s u v : Slot.CPU} {i j : Nat}

structure TraceStage (s v : Slot.CPU) (j : Nat) : Prop where
  state : Secure.Setup.State v j
  sp : stackPtr v = stackPtr s
  saved : Kept s v
  delta : Secure.Delta s v (stackPtr s).toNat
  flags : Secure.SameFlags s v
  same : SameTransport s v

theorem TraceStage.join (a : TraceStage s u i) (b : TraceStage u v j) : TraceStage s v j :=
  ⟨b.state,b.sp.trans a.sp,thenKept a.saved b.saved,
    a.delta.join (b.delta.widen (by rw [a.sp]; exact Nat.le_refl _)),a.flags.then b.flags,a.same.trans b.same⟩

theorem TraceStage.toSaved (stage : TraceStage s u i) : Secure.Setup.Saved s u :=
  .stable stage.delta stage.sp stage.flags

def SequenceThrough : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {s : Slot.CPU},
    ServiceTrace.Run r k t → Main.bootKey r k ≠ none → k ≤ i → i ≤ t →
    Boundary r i s → Secure.Setup.State s 0x13d4 → stackPtr s = 0x103fef930 →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) i t fun l =>
      ∃ u, Boundary r l u ∧ TraceStage s u 0x13f8

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
