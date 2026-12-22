import Kernel.Proofs.KeyHandoffInteriorScheduler
import Kernel.Proofs.AssemblySlice
import Kernel.Proofs.RunGuardFirst
import Kernel.Proofs.FlowCertAssemblyUserIssue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a : PlatformState} {i : Fin 16} {j k n : Nat} {o : StepObs} {ip : Addr}
  {P : Check} {R Z : Resume.Post}

open SlotModel.SysTransition (IssuedCall PidStep PidVisit Queued slotNum)
open SlotModel.Schedule (successor VisitStep)
open RunGuardCold (FirstStop)

variable {l m : Nat} {start sp r : Addr} {online : Bool}

structure FreshSource (i : Fin 16) (x : PlatformState) (start sp : Addr) : Prop where
  owned : SlotModel.Schedule.owner x.cpu.external = (slotNum i).setWidth 32
  runnable : ProcessRun.field x (successor i) ProcessRun.lm.procStateOff = 1
  context : RoleLoader.Context x.cpu.external (successor i) start sp
  ipLow : start.toNat < 2^47
  spLow : sp.toNat < 2^47

theorem FreshSource.queue (src : FreshSource i (traceWith e sig b j) start sp)
    (q : Queued w e (traceWith e sig b) j i r x) : FreshPeer i x start sp :=
  ⟨q.owner.trans src.owned,q.runWord src.runnable,
    q.context (SlotModel.Schedule.successor_ne i) src.context,src.ipLow,src.spLow⟩

theorem FreshSource.pid (src : FreshSource i (traceWith e sig b j) start sp)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 31) :
    KernelPath e sig (j+1) (traceWith e sig b (j+1)) := by
  obtain ⟨_,_,plan⟩ := getpid_logged call nr
  exact KernelPath.guarded plan.toPrefix fun _ q => (src.queue q.queued).kernel call.env q.queued

theorem fresh_at_issue (src : Assembly.Chosen FirstStop w e sig b k x)
    (path : Span e sig (UserRun.UserEdge w e sig b 0) k x j y) :
    ∃ start sp, FreshSource 0 y start sp := by
  obtain ⟨slots,_,run⟩ := RunGuardCold.FirstStop.atIssue src path
  obtain ⟨start,sp,ctx,low,stack⟩ := slots.peer
  exact ⟨start,sp,slots.owned,run,ctx,low,stack⟩

end Kernel.Proofs.Direct.KeyHandoff
