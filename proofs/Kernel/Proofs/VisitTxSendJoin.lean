import Kernel.Proofs.VisitTxSendAnswer
import Kernel.Proofs.VisitTxSendBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit
open Direct.SlotModel.SysTransition (IssuedCall)
open Direct.Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n : Nat} {ip : Addr}

def Stop (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) : Resume.Post :=
  fun k c => AnswerStop w e sig b j 0 k c ∧ Transfer (traceWith e sig b) j k ∧
    RunGuardCold.ParkLocal (traceWith e sig b) k c ∧ QueueCut e sig b k c

theorem Answered.close (out : Answered w e sig b j k c)
    (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1)
      (traceWith e sig b (j+1)) k c) (len : j+1+1 ≤ k) : Stop w e sig b j k c :=
  ⟨out.stop ent call path len,out.transfer ent svc,out.park ent path,out.cur.queue⟩

def AtFailure (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (ip : Addr) : Resume.Post :=
  fun k c => ∃ i a, Dispatch w e sig b j ip i a ∧
    Span e sig (PhysicalTick VisitInvariant w e sig b) i a k c ∧ FailedCut w e sig b j a k c

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
