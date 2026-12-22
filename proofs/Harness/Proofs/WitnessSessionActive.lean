import Harness.Spec.KernelCompat
import Harness.Proofs.WitnessSessionReplay
import Harness.Proofs.BootInductStorageFirst
import Harness.Proofs.WitnessBoot

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Witness

open Harness.Spec.KernelCompat
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Harness.Spec.Runtime
open Device Low Disclosure

variable {r : KernelRun} {k online req copy ret tx rx : Nat} {q : Report}

def noTransfer : Pipes.Tape := fun _ => ⟨.idle,true⟩

theorem noTransfer_pre (n : Nat) : BeforeReply noTransfer n :=
  fun _ _ _ event => by contradiction

theorem stays_idle (same : Pipes.Stays r k) : Pipes.Changes r k 0 .idle := by
  intro d
  have stable := (same.all d).used
  change (Pipes.slot r k (0+1) d).buffer.used = (Pipes.slot r k 0 d).buffer.used at stable
  constructor
  · unfold Pipes.written Pipes.increase
    rw [Pipes.pushed_nil _ (Nat.le_of_eq stable),ite_self]
    rfl
  · unfold Pipes.read Pipes.decrease
    rw [Pipes.popped_nil _ (Nat.le_of_eq stable.symm),ite_self]
    rfl

theorem selected_next (sel : q.Selected r k) (user : (r.state k).cpu.CPL = 3) :
    q.Selected r (k+1) := by
  intro i lt pc cpl
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with hi|rfl
  · exact sel i hi pc cpl
  rw [user] at cpl
  contradiction

noncomputable def atEntry (r : KernelRun) (k : Nat) := preResponse r k 1 (BootInduct.outcome r k)
noncomputable def onWire (r : KernelRun) (k : Nat) := Privacy.pulses engine () (atEntry r k).tape

theorem wire_length (r : KernelRun) (k : Nat) : (onWire r k).length = k+1 := by
  rw [onWire,Privacy.pulses,Engine.length,Session.length]
  rfl

end JobChannel.HTTPS.Agent.Witness
