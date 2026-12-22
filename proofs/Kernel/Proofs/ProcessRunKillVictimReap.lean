import Kernel.Proofs.RunGuardPhysicalExitCarry
import Kernel.Proofs.RunGuardPhysicalTrapOccupied
import Kernel.Proofs.ProcessRunSurvivors
import Kernel.Proofs.ProcessRunKillVictimInactive
import Kernel.Proofs.PrepMsrKillRestore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (CleanupStep ExitMachine)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan
open Kernel.Proofs.Direct.RunGuardCold (ExitReapTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n k : Nat}
  {b d a c : PlatformState} {i p v : Fin 16} {ip : Addr} {t : Nat}

theorem victimScanOccupied (he : EnvValid c6iMetalLayout e)
    (out : Kill.InactiveExit w e sig k a p v j c) :
    Resume.PlanCost e sig (Occupied.SafeTrapTick w e sig)
      (2 + (ProcessRun.Orphan.scanCost v 16 c.cpu.external + 5)) j c
      (fun n u => Span e sig (CleanupStep w e sig) j c n u ∧
        ExitMachine w e u ∧ Trap.Caches c u ∧ SlotModel.DataKept c u ∧ u.cpu.CR3 = c.cpu.CR3 ∧
        u.cpu.RIP = 0x201077 ∧ KeepsRegs [0,1,2] c.cpu.GPR u.cpu.GPR ∧
        Frame Direct.Inputs (ProcessRun.Orphan.result c.cpu.external v 9) u.cpu.external) := by
  have src := ExitMachine.selected out.selected
  have plan := Occupied.followTrapSafe (k := j) (sig := sig) (i := v) (code := 9)
    (SlotModel.Trap.handler he) src.ready src.memory.trap src.seg out.pc out.regs.proc
    out.regs.statusWord ((SlotModel.ProcessRun.Orphan.frame_live (c := c) (.refl _) v).mpr out.victim.live)
  apply plan.history.weaken
  rintro n u ⟨path,_,ready,back,seg,keep,data,cache,_,y,⟨pc,regs,ram⟩,mt⟩
  have checked := path.map (Q := SlotModel.Trap.Checked w e sig)
    fun _ _ _ _ _ hit => hit.physical.logged.1.1.1
  have mem : Frame Direct.Inputs (ProcessRun.Orphan.result c.cpu.external v 9) u.cpu.external := by
    have fr := mt.ordinary.mem
    rw [ram] at fr
    exact fr
  have tables := SlotModel.ProcessRun.Orphan.final_tables mem
  have eq : u.cpu.GPR = y.regs := mt.regs
  refine ⟨path.map fun _ _ _ _ _ hit => CleanupStep.trap hit.physical.logged.1.1.1,
    src.ordinary checked ready back seg keep data tables,cache,data,keep.root,mt.pc.trans pc,?_,mem⟩
  rw [eq]
  exact regs

end Kernel.Proofs.Direct.SlotModel.ProcessKill
