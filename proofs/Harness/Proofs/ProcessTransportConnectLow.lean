import Harness.Proofs.ProcessTransportActiveSetup
import Harness.Proofs.ProcessScrubHelperSpec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall HelperStep HelperCut)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def LowCut (r : KernelRun) (k t i : Nat) : Prop :=
  (ServiceTrace.During (Regular r k t) i t ∧ ¬ AtCall r t) ∧ LowDuring r i t

def UntilReturn (r : KernelRun) (k t i : Nat) (Q : Nat → Prop) : Prop :=
  LowCut r k t i ∨
    ∃ l, i ≤ l ∧ l ≤ t ∧ ServiceTrace.During (Regular r k t) i l ∧ Q l

variable {r : KernelRun} {k i t : Nat} {Q : Nat → Prop}

theorem helperUntilReturn (h : ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t Q) :
    UntilReturn r k t i Q := by
  rcases h with ⟨steps,cut⟩ | ⟨l,lo,hi,steps,done⟩
  · exact .inl ⟨⟨fun j ij jt => (steps j ij jt).1,cut.1⟩,
      fun j ij jt user => (steps j ij jt).below user⟩
  · exact .inr ⟨l,lo,hi,fun j ij jl => (steps j ij jl).1,done⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
