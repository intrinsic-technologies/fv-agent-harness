import Kernel.Proofs.NicExecDirectionBar
import Kernel.Proofs.NicExecProtectedClear
import Kernel.Proofs.EntryRestoreStringStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction NicExec.toClear
boundary_direction NicExec.stopReset
boundary_direction NicExec.stopWait

end Kernel.Proofs.Direct.LoaderBoundary.Direction

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Nat}

theorem toResetPC (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : EgressRun.Unposted b.nic.dev) (pc : b.cpu.RIP = 0x208ed0)
    (sp : b.cpu.GPR[4] = 0x123fe90) (down : memLoad b.cpu.external 0x62a9d8 32 = 0) :
    Resume.PlanCost e sig (PC.protect (ClearStep w e sig)) (failureCount (view b) + 8) i b
      (fun _ c => StringStep b c ∧ AtReset w e b c) := by
  have push := (StringStep.guarded (sig := sig) (i := i) he h.toReady
    (LoaderBoundary.Direction.Checked.NicExec.toClear (x := view b) pc sp down).direction).history
  refine (push.map (Q := PC.protect (ClearStep w e sig)) fun _ _ _ _ _ q => ⟨.guard q.1,q.2⟩).bind (m := 4) ?_
  rintro k a ⟨first,_,firstDF,live,z,⟨y,fail,stack⟩,matchA,fr⟩
  have store := (clearProtected (sig := sig) (i := k) he live stack.pc matchA fr).history
  refine (store.map (Q := PC.protect (ClearStep w e sig))
    fun _ _ _ _ _ q => ⟨q.1.1,q.2⟩).bind (m := 3) ?_
  rintro l d ⟨middle,_,hd,md,fd⟩
  have storeDF : StringStep a d :=
    ⟨(clearFields middle).1,congrArg dfBit (clearFields middle).2⟩
  have regs : d.cpu.GPR = z.regs := md.regs
  have proof := LoaderBoundary.Direction.Checked.NicExec.stopReset (x := view d) md.pc
    (by change d.cpu.GPR[4] = _; rw [regs]; exact stack.sp)
    (by change d.cpu.GPR[7] = _; rw [regs]; exact stack.arg)
  have last := (StringStep.guarded (sig := sig) (i := l) he hd proof.direction).history
  refine (last.map (Q := PC.protect (ClearStep w e sig)) fun _ _ _ _ _ q => ⟨.guard q.1,q.2⟩).weaken ?_
  rintro j c ⟨final,_,lastDF,post,u,reset,mt,fu⟩
  have quiet : Span e sig (Quiet w e sig) i b j c :=
    ((first.map fun _ _ _ _ _ q => q.1.1).trans (middle.map fun _ _ _ _ _ q => q.1.1.1)).trans
      (final.map fun _ _ _ _ _ q => q.1.1)
  rw [reset.ram] at fu
  have frame : Frame (StopOutside w) b.cpu.external c.cpu.external :=
    (stopFrame fail stack).trans ((fd.trans fu).mono fun _ hp => hp.1.1)
  have mem := mt.mem
  rw [reset.ram] at mem
  have endMem : Frame Inputs (stoppedView z).ram c.cpu.external := md.mem.trans mem
  have gpr : c.cpu.GPR = u.regs := mt.regs
  refine ⟨(firstDF.trans storeDF).trans lastDF,readyAfter h quiet post (stopTables h.cpu.world frame),unpostedThrough quiet h.dma idle,
    mt.pc.trans reset.pc,by rw [gpr]; exact reset.sp,by rw [gpr]; exact reset.base,
    ⟨_,stack.saved.clear.inputs endMem⟩,?_,?_,frame⟩
  · refine (endMem.load (a := 0x62a9d8) (n := 32) (by direct_guard [])).trans ?_
    exact read_back z.ram 0x62a9d8 0#32 (by decide) (by decide)
  · exact (endMem.load (a := 0x62a9dc) (n := 32) (by direct_guard [])).trans (stopCode fail stack)

end Kernel.Proofs.Direct.NicExec
