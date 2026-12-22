import Kernel.Proofs.NicExecClear
import Kernel.Proofs.NicExecStopBar
import Kernel.Proofs.NicExecAdmin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {i j : Nat} {x y z : View} {m n : Ram} {r : Regs}

def StopOutside (w : InitialWorld) (p : Addr) :=
  NicAdmin.Protected w p ∧ ¬ Window 0x123fe68 40 p ∧ ¬ Window 0x62a9d8 8 p

omit [Kernel.Proofs.NetworkConfig] in
theorem StopSaved.inputs (h : StopSaved r m) (fr : Frame Inputs m n) : StopSaved r n := by
  apply h.frame
  apply fr.mono
  intro p hp
  unfold Window at hp
  unfold Inputs Workspace
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem StopSaved.clear (h : StopSaved r m) : StopSaved r (memStore m 0x62a9d8 0#32) := by
  apply h.frame
  exact Frame.afterWrite _ _ _ (.refl _) (by decide) (by
    intro p hp lo hi
    unfold Window at hp
    simp only [BitVec.reduceToNat] at lo hi
    omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem stopTables (hw : valid w) (fr : Frame (StopOutside w) m n) :
    Frame BootPT.area m n := by
  apply fr.mono
  intro p hp
  refine ⟨⟨Inputs.stable hw (Direct.Inputs.tables hp),?_⟩,?_,?_⟩
  · unfold NicMemory
    rw [nic_addr hw]
    change ¬ DeviceSafe p
    unfold BootPT.area at hp
    unfold DeviceSafe
    omega
  all_goals unfold BootPT.area at hp; unfold Window; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem stopFrame (fail : Failure x y) (push : StopPushed y z) :
    Frame (StopOutside w) x.ram (stoppedView z).ram := by
  change Frame _ x.ram (memStore z.ram 0x62a9d8 0#32)
  rw [push.ram]
  refine Frame.afterWrite (stopStack y) _ _ ?_ (by decide) ?_
  unfold stopStack
  refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
  refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
  refine Frame.afterWrite _ _ _ (fail.frame.mono ?_) (by decide) ?_
  · intro p hp
    unfold StopOutside Window at hp
    unfold Window
    omega
  all_goals
    intro p hp lo hi
    unfold StopOutside Window at hp
    simp only [BitVec.reduceToNat] at lo hi
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem stopCode (fail : Failure x y) (push : StopPushed y z) :
    memLoad (stoppedView z).ram 0x62a9dc 32 = failureCode x := by
  change memLoad (memStore z.ram 0x62a9d8 0#32) 0x62a9dc 32 = _
  rw [push.ram]
  direct_readback [stopStack]
  exact fail.code

structure AtReset (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  idle : EgressRun.Unposted c.nic.dev
  pc : c.cpu.RIP = 0x20944e
  sp : c.cpu.GPR[4] = 0x123fe70
  base : c.cpu.GPR[3] = 0xa8000054
  saved : ∃ r, StopSaved r c.cpu.external
  off : memLoad c.cpu.external 0x62a9d8 32 = 0
  code : memLoad c.cpu.external 0x62a9dc 32 = failureCode (view b)
  frame : Frame (StopOutside w) b.cpu.external c.cpu.external

theorem toReset (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : EgressRun.Unposted b.nic.dev) (pc : b.cpu.RIP = 0x208ed0)
    (sp : b.cpu.GPR[4] = 0x123fe90) (down : memLoad b.cpu.external 0x62a9d8 32 = 0) :
    Resume.PlanCost e sig (ClearStep w e sig) (failureCount (view b) + 8) i b
      (fun _ c => AtReset w e b c) := by
  have push := (followGuard (sig := sig) (i := i) he h.toReady
    (toClear (x := view b) pc sp down)).history
  refine (push.map (Q := ClearStep w e sig) fun _ _ _ _ _ q => .guard q).bind (m := 4) ?_
  rintro k a ⟨first,_,live,z,⟨y,fail,stack⟩,matchA,fr⟩
  refine (clearPlan (sig := sig) (i := k) he live stack.pc matchA fr).history.bind (m := 3) ?_
  rintro l d ⟨middle,_,hd,md,fd⟩
  have regs : d.cpu.GPR = z.regs := md.regs
  have proof := stopReset (x := view d) md.pc
    (by change d.cpu.GPR[4] = _; rw [regs]; exact stack.sp)
    (by change d.cpu.GPR[7] = _; rw [regs]; exact stack.arg)
  have last := (followGuard (sig := sig) (i := l) he hd proof).history
  refine (last.map (Q := ClearStep w e sig) fun _ _ _ _ _ q => .guard q).weaken ?_
  rintro j c ⟨final,_,post,u,reset,mt,fu⟩
  have quiet : Span e sig (Quiet w e sig) i b j c :=
    ((first.map fun _ _ _ _ _ q => q.1).trans (middle.map fun _ _ _ _ _ q => q.1)).trans
      (final.map fun _ _ _ _ _ q => q.1)
  rw [reset.ram] at fu
  have frame : Frame (StopOutside w) b.cpu.external c.cpu.external :=
    (stopFrame fail stack).trans ((fd.trans fu).mono fun _ hp => hp.1.1)
  have mem := mt.mem
  rw [reset.ram] at mem
  have endMem : Frame Inputs (stoppedView z).ram c.cpu.external := md.mem.trans mem
  have gpr : c.cpu.GPR = u.regs := mt.regs
  refine ⟨readyAfter h quiet post (stopTables h.cpu.world frame),unpostedThrough quiet h.dma idle,
    mt.pc.trans reset.pc,by rw [gpr]; exact reset.sp,by rw [gpr]; exact reset.base,
    ⟨_,stack.saved.clear.inputs endMem⟩,?_,?_,frame⟩
  · refine (endMem.load (a := 0x62a9d8) (n := 32) (by direct_guard [])).trans ?_
    exact read_back z.ram 0x62a9d8 0#32 (by decide) (by decide)
  · exact (endMem.load (a := 0x62a9dc) (n := 32) (by direct_guard [])).trans (stopCode fail stack)

end Kernel.Proofs.Direct.NicExec
