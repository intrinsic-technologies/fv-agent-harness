import Kernel.Proofs.FlowCertTransportEarlyLinkLoop
import Kernel.Proofs.NicBarLinkLast

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {up : Bool} {start dis : Nat}

theorem lastDrainKept (he : EnvValid c6iMetalLayout e) (pre : LinkDrain.Begin w e sig b start dis h up i x) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x
      (LinkDrain.Checked w e sig b start dis i x) := by
  have bound := pre.bound
  unfold LinkPoll.limit at bound
  apply (drainRoundKept Drain.drain Ack.second secondAckCheck he pre.entry (by omega)).bind
  intro k z scan
  have first := LinkPoll.Pass.round scan
  rcases scan.last pre.entry with failure|⟨q,_,_,atTest,now,confirmed⟩
  · exact .here ⟨first,scan.keep,.inl failure⟩
  apply (emptyPlanKept (sig := sig) (i := k) he scan.ready atTest).plan.weaken
  intro j y test
  refine ⟨first.trans (LinkDrain.emptyPass test now.state),
    scan.keep.trans (test.keep.mono (by intro t ht; simp at ht ⊢; omega)),?_⟩
  rcases test.pc with failed|ok
  · exact .inl failed
  exact .inr ⟨ok,k,z,q,first,now,confirmed,scan.disabled pre.entry pre.disabled,test⟩

end Kernel.Proofs.Direct.NetRun.Early
