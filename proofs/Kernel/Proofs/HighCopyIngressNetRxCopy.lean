import Kernel.Proofs.HighCopyIngressAfterStep
import Kernel.Proofs.HighCopyStackRxFrame
import Kernel.Proofs.HighCopyRoutePlan
import Kernel.Proofs.FamilyVmRxCopy
import Kernel.Proofs.FamilyVmRxCopySpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress.RxCopy
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Ena Kernel.Proofs.Checked.Execution
open Direct.SlotModel.StackOnly.HighCert (RxWindow)
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k : Nat} {pkt : RxCompletion} {cap : Addr}

theorem RxLive.copyRead (l : RxLive (accept w) e sig b pkt cap k) :
    CopyRead w e sig b k (RxWindow pkt cap) := by
  intro p _ hp _
  obtain ⟨g,_,lv⟩ := l.2 p hp
  exact live_iff.mpr ⟨g,lv⟩

end Kernel.Proofs.Direct.RunIngress.RxCopy

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunService (Reading Preserves Held rxLog_away rxLog_ctrl)
open Kernel.Proofs.Direct.RunIngress.RxCopy (RxLive)
open Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
  (RxStart RxWindow RxJournal RxVisit)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j h k : Nat} {o : StepObs} {va cap : Addr} {m : Ram}
  {pkt : RxCompletion} {live : List RxCompletion}

structure RxCopyTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (va cap : Addr) (m : Ram) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  visit : RxVisit pkt va cap m w e sig k a c o
  actual : traceWith e sig b k = a
  reading : Reading e sig b h pkt live k a
  bytes : RxLive (RunIngress.accept w) e sig b pkt cap k
  request : Transport.request FsRun.lm pin (traceWith e sig b) j k 35
  copy : Transport.receiveCopy FsRun.lm pin (traceWith e sig b) k
    (fun i => storesAt e (steppedWith e sig b i)) (CoveredPrefix e sig b)
  stores : Transport.ioStores FsRun.lm pin (traceWith e sig b) k (storesAt e (steppedWith e sig b k))

theorem RxCopyTick.secure (tick : RxCopyTick w e sig b j h pkt live va cap m k a c o) :
    HighCert.KernelSecure (RxWindow pkt cap) (RxJournal pkt va cap m) w e sig k a c o ∧
      RunIngress.CopyRead w e sig b k (RxWindow pkt cap) :=
  ⟨tick.visit.1.kernel,tick.bytes.copyRead⟩

theorem RxCopyTick.ring (tick : RxCopyTick w e sig b j h pkt live va cap m k a c o) :
    RunIngress.RxCopy.RingTick e sig b k a c o :=
  ⟨tick.visit.1.kernel.kernel.edge,.inl (.slotTrace tick.visit.1.trace.trace rxLog_away rxLog_ctrl)⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
