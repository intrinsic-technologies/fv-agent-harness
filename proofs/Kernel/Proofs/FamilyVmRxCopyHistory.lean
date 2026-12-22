import Kernel.Proofs.FamilyVmRxCopy
import Kernel.Proofs.FamilyVmRxCopySpan
import Kernel.Proofs.IngressRunAccepted

namespace Kernel.Proofs.Direct.RunIngress.RxCopy
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open Direct.SlotModel.StackOnly.HighCert (RxWindow)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {e : PlatformEnv} {sig : SignalSchedule} {b x y z : PlatformState}
  {k h h' r j v u0 s0 : Nat} {o : StepObs} {live live' S : List RxCompletion}
  {c pkt : RxCompletion} {cap : Addr} {f : ByteArray} {t : BusCpu}

def RxArrived (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (pkt : RxCompletion)
    (cap : Addr) (f : ByteArray) : Prop :=
  ∀ j, e.rxFrames j = some f → RunService.produced e sig b j ≤ pkt.producer →
    pkt.producer < RunService.produced e sig b (j+1) →
    f ∈ (obsWith e sig b j).rxFrames ∧ ∀ p, RxWindow pkt cap p →
      ∃ pos value, ⟨.payload pos pkt.id, p, value⟩ ∈ (obsWith e sig b j).deviceJournal

end Kernel.Proofs.Direct.RunIngress.RxCopy
