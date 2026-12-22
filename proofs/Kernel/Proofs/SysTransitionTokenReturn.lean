import Kernel.Proofs.SysTransitionTokenCopy
import Kernel.Proofs.ScheduleRunTrap

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Token
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {x y : View} {ax : Addr}

structure AfterCopy (x : View) : Prop where
  pc : x.pc = 0x200a9f
  sp : x.regs[4] = 0x123ff10
  ret : memLoad x.ram 0x123ff18 64 = 0x200cae

structure Unwound (x : View) (ip ax : Addr) (y : View) : Prop where
  pc : y.pc = ip
  value : y.regs[0] = ax
  bp : y.regs[5] = memLoad x.ram 0x123ff10 64
  sp : y.regs[4] = 0x123ff18
  keep : KeepsRegs [0,4,5] x.regs y.regs
  mem : y.ram = x.ram

theorem unwind (entry : AfterCopy x) :
    Code 3 x (Unwound x (if x.regs[0] = 0 then 0x200aa5 else 0x200aac) x.regs[0]) := by
  apply AvoidCert.atPc entry.pc
  slot_avoid_step ip200a9f with []
  slot_avoid_step ip200aa2 with [entry.sp]
  · slot_guard []
  refine AvoidCert.jcc ip200aa3 0x200aac 0x200aa5 (by decide) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,by simp,by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    have test (af : Bool) (v : Addr) : condHolds 5 (testSpec af v v) = !(v == 0) :=
      Schedule.test_ne _ _
    rw [test]
    simp
  · intro j hj keep
    have n4 : 4 ≠ j := by simp at keep; omega
    have n5 : 5 ≠ j := by simp at keep; omega
    simp [n4,n5]

private theorem readSizeValue (s : Unwound x 0x200aa5 ax y) (len : Addr)
    (rd : memLoad y.ram 0x226bb8#64 64 = len) :
    Code 1 y (Unwound x 0x200aac len) := by
  apply AvoidCert.atPc s.pc
  slot_avoid_step ip200aa5 with [rd]
  · exact insideFile (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp [s.bp],by simp [s.sp],?_,s.mem⟩
  intro j hj keep
  have ne : 0 ≠ j := by simp at keep; omega
  simp [ne,s.keep j hj keep]

theorem readSize (s : Unwound x 0x200aa5 ax y) :
    Code 1 y (Unwound x 0x200aac (size x.ram)) :=
  readSizeValue s (size x.ram) (by rw [s.mem]; rfl)

structure Returned (x : View) (ax : Addr) (z : View) : Prop where
  pc : z.pc = 0x200cae
  value : z.regs[0] = ax
  sp : z.regs[4] = 0x123ff20
  bp : z.regs[5] = memLoad x.ram 0x123ff10 64
  keep : KeepsRegs [0,4,5] x.regs z.regs
  mem : z.ram = x.ram

theorem leave (entry : AfterCopy x) (s : Unwound x 0x200aac ax y) :
    Code 1 y (Returned x ax) := by
  have sp : y.sp = 0x123ff18 := s.sp
  refine AvoidCert.retTo ip200aac 0x200cae (by decide) s.pc ?_ ?_ (.done ?_)
  · rw [sp]
    direct_bounds
  · rw [s.mem,sp,entry.ret]
  refine ⟨rfl,by simp [View.put,s.value],by simp [View.put,sp],by simp [View.put,s.bp],?_,s.mem⟩
  intro j hj keep
  have ne : 4 ≠ j := by simp at keep; omega
  simp [View.put,ne,s.keep j hj keep]

/-- A nonzero copy result is returned unchanged. A successful copy reloads the file size. -/
theorem finish (entry : AfterCopy x) :
    Code (if x.regs[0] = 0 then 5 else 4) x
      (Returned x (if x.regs[0] = 0 then size x.ram else x.regs[0])) := by
  have c := unwind entry
  by_cases ok : x.regs[0] = 0
  · simp only [ite_eq_left ok] at c ⊢
    refine c.bind (k := 2) fun _ s => ?_
    exact (readSize s).bind (k := 1) fun _ t => leave entry t
  · simp only [ite_eq_right ok] at c ⊢
    exact c.bind (k := 1) fun _ s => leave entry s

theorem loaderOutside (p : Addr) (hp : SlotModel.LoaderBoundary.Protected p) : Outside p := by
  intro hit
  unfold Window at hit
  rcases hp with (cur|⟨i,role⟩)|pt
  · unfold Window at cur
    omega
  · have := i.isLt
    unfold Window at role
    omega
  · unfold BootPT.area at pt
    omega

end Kernel.Proofs.Direct.SlotModel.SysTransition.Token
