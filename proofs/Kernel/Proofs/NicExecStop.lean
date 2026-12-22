import Kernel.Proofs.ColdGuardSlotRules
import Kernel.Proofs.NicExecStopSites
import Kernel.Proofs.NicExecStart

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

variable {x y z : View} {m : Ram} {r : Regs}

def stopStack (x : View) : Ram :=
  memStore (memStore (memStore x.ram 0x123fe80 x.regs[5]) 0x123fe78 x.regs[3])
    0x123fe70 x.regs[0]

structure StopSaved (r : Regs) (m : Ram) : Prop where
  bx : memLoad m 0x123fe78 64 = r[3]
  bp : memLoad m 0x123fe80 64 = r[5]
  ret : memLoad m 0x123fe88 64 = 0x208f0d

theorem StopSaved.frame {n : Ram} (h : StopSaved r m)
    (keep : Frame (Window 0x123fe78 24) m n) : StopSaved r n := by
  have area : Inside (Window 0x123fe78 24) 0x123fe78 24 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ⟨(keep.load (a := 0x123fe78) (n := 64) (area.sub 0 8 (by decide))).trans h.bx,
    (keep.load (a := 0x123fe80) (n := 64) (area.sub 8 8 (by decide))).trans h.bp,
    (keep.load (a := 0x123fe88) (n := 64) (area.sub 16 8 (by decide))).trans h.ret⟩

theorem stopStack_saved (ret : memLoad x.ram 0x123fe88 64 = 0x208f0d) :
    StopSaved x.regs (stopStack x) := by
  constructor <;> direct_readback [stopStack]
  exact ret

structure StopPushed (x y : View) : Prop where
  pc : y.pc = 0x209426
  sp : y.regs[4] = 0x123fe70
  arg : y.regs[7] = 0
  ram : y.ram = stopStack x
  saved : StopSaved x.regs y.ram

theorem stopSave (pc : x.pc = 0x209420) (sp : x.regs[4] = 0x123fe88) (arg : x.regs[7] = 0)
    (ret : memLoad x.ram 0x123fe88 64 = 0x208f0d) :
    GuardCert 4 x (StopPushed x) := by
  apply GuardCert.atPc pc
  guard_step ip209420 with [sp]
  · direct_guard [sp]
  guard_step ip209421 with [sp]
  guard_step ip209424 with [sp]
  · direct_guard [sp]
  guard_step ip209425 with [sp]
  · direct_guard [sp]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,rfl,stopStack_saved ret⟩
  · simp
  · simp [arg]

def stoppedView (x : View) : View :=
  ⟨0x209430,x.regs,x.flags,memStore x.ram 0x62a9d8 0#32⟩

structure StopReset (x y : View) : Prop where
  pc : y.pc = 0x20944e
  sp : y.regs[4] = 0x123fe70
  base : y.regs[3] = 0xa8000054
  ram : y.ram = x.ram

theorem stopReset (pc : x.pc = 0x209430) (sp : x.regs[4] = 0x123fe70) (arg : x.regs[7] = 0) :
    GuardCert 3 x (StopReset x) := by
  apply GuardCert.atPc pc
  refine .issue ip209430 rfl trivial (fun _ => .nil) (fun q => ?_)
  change GuardCert 2 ⟨0x209432,x.regs,(testSpec (oracleBit q.oracle)
    (x.regs[7].setWidth 32) (x.regs[7].setWidth 32)).store x.flags,x.ram⟩ _
  rw [arg]
  refine GuardCert.jcc ip209432 0x209449 0x209434 (by decide +kernel)
    (by decide) (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  refine GuardCert.issue ip209449 rfl trivial (fun _ => .nil) (fun _ => .done ?_)
  change StopReset x ⟨0x20944e,x.put 3 0xa8000054,_,x.ram⟩
  exact ⟨rfl,by simp [View.put,sp],by simp [View.put],rfl⟩

structure WaitCall (x y : View) : Prop where
  pc : y.pc = 0x209c30
  sp : y.regs[4] = 0x123fe68
  di : y.regs[7] = 8
  si : y.regs[6] = 8
  bx : y.regs[3] = x.regs[3]
  ram : y.ram = memStore x.ram 0x123fe68 0x209471#64
  read : memLoad y.ram 0x123fe68 64 = 0x209471

theorem stopWait (pc : x.pc = 0x209462) (sp : x.regs[4] = 0x123fe70) :
    GuardCert 3 x (WaitCall x) := by
  apply GuardCert.atPc pc
  guard_step ip209462 with [sp]
  guard_step ip209467 with [sp]
  refine GuardCert.weaken (guardedCall (dest := 0x209c30) (ret := 0x209471) (stack := 0x123fe68)
    ip20946c rfl (by decide +kernel) (by decide) (by decide) (by simp [sp])
    (by direct_guard []) (by decide)) ?_
  intro y call
  refine ⟨call.pc,call.sp,?_,?_,?_,call.ram,call.read⟩
  · rw [call.keep 7 (by decide) (by decide)]
    simp
  · rw [call.keep 6 (by decide) (by decide)]
    simp
  · rw [call.keep 3 (by decide) (by decide)]
    simp

private theorem nonzero (af : Bool) (a : BitVec 32) :
    condHolds 5 (testSpec af a a) = true ↔ a ≠ 0 := by
  change (!(a &&& a == 0)) = true ↔ _
  rw [BitVec.and_self]
  simp

theorem stopWaitResult (pc : x.pc = 0x209471) :
    GuardCert 2 x (fun y => y.pc = (if x.regs[0].setWidth 32 = 0 then 0x209475 else 0x20947b) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply GuardCert.atPc pc
  refine .issue ip209471 rfl trivial (fun _ => .nil) (fun q => ?_)
  change GuardCert 1 ⟨0x209473,x.regs,(testSpec (oracleBit q.oracle)
    (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
  refine GuardCert.jcc ip209473 0x20947b 0x209475 (by decide +kernel)
    (by decide) (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,nonzero,ne_eq,ite_not]

structure StopExit (r : Regs) (x y : View) : Prop where
  pc : y.pc = 0x208f0d
  sp : y.regs[4] = 0x123fe90
  bx : y.regs[3] = r[3]
  bp : y.regs[5] = r[5]
  ram : y.ram = x.ram

theorem stopExit (pc : x.pc = 0x20947b) (sp : x.regs[4] = 0x123fe70)
    (h : StopSaved r x.ram) : GuardCert 4 x (StopExit r x) := by
  apply GuardCert.atPc pc
  guard_step ip20947b with [sp]
  guard_step ip20947f with [sp]
  · direct_guard []
  guard_step ip209480 with [sp]
  · direct_guard []
  refine GuardCert.retTo ip209481 0x208f0d (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard []
  · exact h.ret
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  all_goals try simp
  · exact h.bx
  · exact h.bp

end Kernel.Proofs.Direct.NicExec
