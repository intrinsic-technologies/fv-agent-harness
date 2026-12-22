import Kernel.Proofs.FamilyExecCommitOrphan
import Kernel.Proofs.FamilyExecCommitReplay
import Kernel.Proofs.VisitExitGroupTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan
open Kernel.Proofs.Direct.NetRun.DenialVisit (AtCut PassiveEffects PhysicalPlan ServiceOrigin
  VisitInvariant)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f z : PlatformState} {k j l t start : Nat} {ip : Addr} {o : StepObs}

theorem ExecOrphan.scanPlanS (h : ExecOrphan w e sig i l f t z)
    (v : ExecFailed w e sig b i j a l f) (hb : Booted pin w e b)
    (cut : CommitInput w e sig b k i ip j a) :
    Resume.PlanCost e sig (Occupied.SafeKernelTick w e sig) (2 + (Orphan.scanCost i 16 z.cpu.external + 5))
      t z (ExecScanned w e sig i f t z) := by
  have live : Transport.live ProcessRun.lm f i := .inl (v.runnableFrom cut)
  have plan := Occupied.followKernelSafe (sig := sig) (k := t) (i := i) (code := exitStatus (view f))
    (kernelHandler hb.2.1) h.entry.machine.ready (h.kernel v) h.entry.pc h.entry.regs.proc
    h.entry.regs.statusWord (RunGuardCold.orphanLive live h.entry.roles)
  apply plan.history.weaken
  rintro s u ⟨log,_,ready,seg,keep,data,_,y,⟨pc,regs,same⟩,mt⟩
  have fr := mt.mem
  rw [same] at fr
  have eq : u.cpu.GPR = y.regs := mt.regs
  refine ⟨log.map (fun _ _ _ _ _ tick => tick.physical.logged),ready,seg,keep,data,
    mt.pc.trans pc,?_,fr⟩
  rw [eq]
  exact (regs 4 (by decide) (by simp)).trans h.entry.sp

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
