import Kernel.Proofs.FamilyVectorIOWriteFilterAlias
import Kernel.Proofs.FamilyVectorIOFreshWrite

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorWriteVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.VectorIO (SegCheckS0)
open Kernel.Proofs.Direct.SlotModel.VectorIO.Writev (Caller WritevDone writevTrapPlanF0 writevFilterFrameF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem writevBodyFilter {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {i : Fin 16} {j : Nat} {a : PlatformState} (he : EnvValid c6iMetalLayout e)
    (caller : Caller 0x123fda0 0x200cae (view a)) (env : VectorIO.Env i 0x123fda0 (view a))
    (ready : SlotModel.HighCert.Ready w e a) (seg : Trap.Segments a)
    (fs : Direct.FsRun.RuntimeTables w a.cpu.external) (io : DwordCompare.Write.Resources a.cpu.external)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheckS0 w e sig (i ≠ 0) (SlotModel.HighCopy.PoolLog w) j a)
      n j a (fun _ c => SlotModel.HighCert.TrapResult (fun _ => False) w e a
        (WritevDone w 0x123fda0 0x200cae (view a)) c ∧ Direct.SysTransition.kernelCode c.cpu.CS ∧
        Frame (Window 0x62a9c0 22) a.cpu.external c.cpu.external) := by
  obtain ⟨n,pos,path⟩ := writevTrapPlanF0 (C := i ≠ 0) (sig := sig) (j := j)
    he caller env (by decide) id ready seg fs io kc
  refine ⟨n,pos,path.weaken ?_⟩
  rintro _ c ⟨res,code⟩
  refine ⟨?_,code,writevFilterFrameF res⟩
  obtain ⟨rd,sc,kp,dk,cache,back,y,out,rel,fr⟩ := res
  have driver : Frame DwordCompare.Write.DriverWindow (view a).ram y.ram := by
    apply out.drv.mono
    intro q hq
    unfold DwordCompare.Write.DriverWindow at hq
    unfold DwordCompare.Write.FilterDriverWindow
    exact ⟨by omega,hq.2⟩
  exact ⟨rd,sc,kp,dk,cache,back,y,⟨out.pc,out.sp,out.bx,out.bp,out.r12,out.r13,out.r14,
    out.r15,out.kept,driver,out.high,out.tables,out.chan⟩,rel,fr⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorWriteVisit
