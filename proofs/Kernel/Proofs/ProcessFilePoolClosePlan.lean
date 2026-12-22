import Kernel.Proofs.ProcessFilePoolHandler
import Kernel.Proofs.ProcessFilePoolDescriptorPlan
import Kernel.Proofs.FsSyscallCloseAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool

open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRecovery.SysClose (CloseRun closedRam handler_tables fresh_ready)
open SlotModel.FsRecovery.Close (ReleaseP UsedAt)
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits Leaf Widen)
open Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem closePlan {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}
    (route : Dispatch) (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : ProcessView.nr (traceWith e sig b) j = 5)
    (peer : i ≠ 1) : Resume.PrefixPlan e sig ReleaseTick (j+1) (traceWith e sig b (j+1))
      (AnswerStop w e sig b j i) := by
  apply (releaseDispatch route ent call nr (by decide)).bind
  rintro m h ⟨k,a,pre,src,hist,sel,kp,dk,x,y,fresh,hd,mt⟩
  have rt : FsRun.RuntimeTables w a.cpu.external :=
    ent.src.resources.tables.frame (src.frame.mono fun _ hp => FsRun.Records.input hp)
  have cert := SlotModel.FsRecovery.SysClose.Pool.handler (U := UsedAt (closedRam x i))
    peer fresh hd (handler_tables fresh hd rt sel.ready mt)
    (fresh_ready src.origin fresh) fun _ h => h
  have plan := releaseBody (k := m) (sig := sig)
    (Widen.input fun _ hp => ReleaseP.input hp) (SlotModel.kernelHandler call.env)
    sel.ready sel.kernel cert mt
  apply plan.weaken
  rintro t d ⟨wide,elapsed,rd,kd,kp2,dk2,_,z,⟨sched,tz,v,ex,ram⟩,mz⟩
  have avoid := wide.map (Q := Registry.PC.Avoid.Step
    (ReleaseP (UsedAt (closedRam x i))) w e sig) fun _ _ _ _ _ s => Leaf.original s
  have run : CloseRun w e sig b j i ip k a t d :=
    ⟨src,m,h,x,y,hist,avoid,fresh,hd,mt,sel,kp,dk,rd,kd,kp2,dk2,z,v,sched,tz,ex,ram,mz⟩
  have body : Span e sig (RunGuardCold.Altered.Step w e sig) k a t d :=
    (hist.map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofHistory s).trans
      (avoid.map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofAvoid s fun _ hp => .inl hp)
  have start := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _)
    (fun _ _ _ _ prev _ _ => Nat.le.step prev)
  have entered := hist.fold (fun u _ => k ≤ u) (Nat.le_refl _)
    (fun _ _ _ _ prev _ _ => Nat.le.step prev)
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨r,post⟩ := run.post call ent.src pre body (by omega) (BitVec.eq_of_toNat_eq nr)
  have pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 t d :=
    ⟨ent.here,ent.src,chk,call,post⟩
  exact ⟨r,pk.ready (by decide) (run.resources call ent.src pre body post.tables)⟩

end Kernel.Proofs.Direct.ProcessFilePool
