import Kernel.Proofs.ProcessRunExitStack
import Kernel.Proofs.LoaderBoundaryAvoid

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {P : Addr → Prop} {a ret : Addr} {x : View} {r : Regs}

theorem exit_restore_guarded (pc : x.pc = 0x201077) (sp : x.regs[4] = a) (area : ExitArea a)
    (target : ret.toNat < 2^30) (h : ExitSaved r a ret x.ram) :
    AvoidCert P SlotModel.Site 6 x (ExitRestored r a ret x) := by
  have src := area.inside.mono (fun _ => Workspace.input)
  apply AvoidCert.atPc pc
  slot_avoid_step ip201077 with [sp]
  slot_avoid_step ip20107b with [BitVec.add_assoc]
  · exact src.sub 8 8 (by decide)
  slot_avoid_step ip20107c with [BitVec.add_assoc]
  · exact src.sub 16 8 (by decide)
  slot_avoid_step ip20107e with [BitVec.add_assoc]
  · exact src.sub 24 8 (by decide)
  slot_avoid_step ip201080 with [BitVec.add_assoc]
  · exact src.sub 32 8 (by decide)
  refine AvoidCert.retTo ip201081 ret target rfl ?_ ?_ ?_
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

end Kernel.Proofs.Direct.SlotModel.ProcessRun
