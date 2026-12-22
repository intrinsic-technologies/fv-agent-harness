import Kernel.Proofs.UserFaultGuardPop
import Kernel.Proofs.ProcessRunKillFramed
import Kernel.Proofs.AssemblyDriverFramedNetwork
import Kernel.Proofs.AssemblyDriverFramedOrigin
import Kernel.Proofs.AssemblyDriverFramedPlan
import Kernel.Proofs.AssemblyDriverFramedPrefix
import Kernel.Proofs.AssemblyDriverFramedRule

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ExitArea ExitSaved ExitRestored)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem victimRestore {x : View} {a ret : Addr} {r : Direct.ProcessRun.Regs}
    (pc : x.pc = 0x201077) (sp : x.regs[4] = a) (area : ExitArea a)
    (target : ret.toNat < 2^30) (h : ExitSaved r a ret x.ram) :
    SysTransition.History.Safe.Proof 6 x (ExitRestored r a ret x) := by
  have src := area.inside.mono (fun _ => Workspace.input)
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201077 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip20107b rfl sameMx) with [BitVec.add_assoc]
  · exact src.sub 8 8 (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip20107c rfl sameMx) with [BitVec.add_assoc]
  · exact src.sub 16 8 (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip20107e rfl sameMx) with [BitVec.add_assoc]
  · exact src.sub 24 8 (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip201080 rfl sameMx) with [BitVec.add_assoc]
  · exact src.sub 32 8 (by decide)
  refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessRun.ip201081 rfl sameMx) ret target rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact src.sub 40 8 (by decide)
  · exact h.fetch
  apply AvoidCert.done
  refine ⟨rfl,by simp [BitVec.add_assoc],?_,?_,?_,?_,?_,rfl⟩
  · simpa using h.bx
  · simpa using h.bp
  · simpa using h.r14
  · simpa using h.r15
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,
    Ne.symm keep.2.2.2.1,Ne.symm keep.2.2.2.2]

end Kernel.Proofs.Direct.SlotModel.ProcessKill

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.ProcessKill Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked victimRestore
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.ProcessKill.Checked Kernel.Proofs.Direct.SlotModel.ProcessKill.Framed victimRestore
