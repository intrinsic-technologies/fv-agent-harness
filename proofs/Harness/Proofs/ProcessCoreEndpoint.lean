import Harness.Proofs.ProcessCoreIssue
import Kernel.Proofs.ProcessDescriptorsPhysical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.Gate JobChannel.CoreTransfer
open _root_.JobChannel.Harness (Pipe)
open Kernel.Proofs.Direct (pin_eq_pinned)
open Kernel.Proofs.Direct.ProcessDescriptors (Rebinds bootIndex)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)
variable {r : KernelRun} {k n i : Nat} {s origin : CPU} {d : Pipe}
  {a : BitVec 64} {pre b : Bytes}

theorem ReadsWrites.retained (h : ReadsWrites r k i) (fd : Nat)
    (t : Nat) (lo : k ≤ t) (hi : t < k+i) (call : Call Kernel.Proofs.Direct.pin r.state 2 t) :
    ¬ Rebinds (r.state t) fd := by
  rw [pin_eq_pinned] at call
  rcases h t lo hi call with read | write
  · unfold ProcessView.nr at read
    rw [Rebinds,read]
    exact id
  · unfold ProcessView.nr at write
    rw [Rebinds,write]
    exact id

theorem Position.endpoint (p : Position r k n i s) (trace : Scheduled r k n)
    (req : Request origin d a s pre b) (call : Call large r.state 2 (k+i)) :
    ProcessView.Endpoint r.state 2 (k+i) (Pipes.index d) d.writes := by
  have sel : (Pipes.fd d d.writes).val = (r.state (k+i)).cpu.GPR[7].toNat := by
    rw [(p.matched.scalar_call req).2]
    cases d <;> rfl
  have idx : Transport.endpoint 2 (Pipes.fd d d.writes).val =
      bootIndex (Pipes.index d) d.writes + 1 := by cases d <;> decide
  have callPin : Call Kernel.Proofs.Direct.pin r.state 2 (k+i) := by
    rw [pin_eq_pinned]
    exact call
  exact Kernel.Proofs.Direct.ProcessDescriptors.endpoint
    (i := 2) (fd := Pipes.fd d d.writes) (p := Pipes.index d) (write := d.writes)
    (boot_fixed r) trace.first (trace.covered.mono (Nat.add_le_add_left p.hi k))
    callPin sel idx (p.before.retained _)

end JobChannel.HTTPS.Agent.ProcessCore
