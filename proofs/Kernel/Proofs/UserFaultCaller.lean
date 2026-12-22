import Kernel.Proofs.UserFaultSignal
import Kernel.Proofs.SlotModelTrapCert
import Kernel.Proofs.SysTransitionRequest

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun (lm entryAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false
set_option pp.maxSteps 320

variable {i : Fin 16} {j : Fin 32} {x y z : View}

structure Caller (i : Fin 16) (j : Fin 32) (x : View) : Prop where
  pc : x.pc = 0x200d00
  sp : x.regs[4] = 0x123ff48
  arg : x.regs[7] = 0x123ff50
  ret : memLoad x.ram 0x123ff48 64 = 0x20749b
  num : memLoad x.ram 0x123ffc8 64 = BitVec.ofNat 64 j.val
  slot : ramReadU32 x.ram lm.currentSlotAddr = i.val.toUInt32

theorem stack_input {p : Addr} (lo : 0x1220000 ≤ p.toNat) (hi : p.toNat+8 ≤ 0x1240000) :
    Inside Trap.Inputs p 8 :=
  ⟨by omega,by omega,fun _ a b =>
    .inl (Workspace.input (.inr (.inl ⟨by omega, by omega⟩)))⟩

theorem Caller.call (h : Caller i j x) :
    Trap.Cert (steps j) x (Exiting (saved x) i (signal j.val)) := by
  apply Trap.Cert.ofSlot
  apply dispatch j h.pc h.sp h.arg _ h.num
  rw [SysTransition.current_load,h.slot]
  rfl

def OutsidePush (p : Addr) : Prop := Trap.Inputs p ∧ ¬ Window 0x123ff28 32 p

theorem guards_outside {p : Addr} (hp : SysTransition.GuardBytes p) : OutsidePush p := by
  refine ⟨.inl (SysTransition.GuardBytes.input hp),?_⟩
  rcases hp with cur | ⟨u,role⟩
  · unfold Window at cur ⊢
    omega
  · unfold Window at role ⊢
    omega

structure AtExit (i : Fin 16) (j : Fin 32) (x z : View) : Prop where
  pc : z.pc = 0x200f70
  sp : z.regs[4] = 0x123ff28
  bx : z.regs[3] = 0x123ff50
  proc : z.regs[7] = entryAddr i
  si : z.regs[6] = signal j.val
  fetch : memLoad z.ram 0x123ff28 64 = 0x200d7d
  ret : memLoad z.ram 0x123ff48 64 = 0x20749b
  frame : Frame OutsidePush x.ram z.ram

theorem Caller.exit (h : Caller i j x) (run : Exiting (saved x) i (signal j.val) y)
    (mt : Trap.Matches y z) : AtExit i j x z := by
  refine ⟨mt.pc.trans run.pc,(congrArg (·[4]) mt.regs).trans run.sp,
    (congrArg (·[3]) mt.regs).trans run.bx,(congrArg (·[7]) mt.regs).trans run.proc,
    (congrArg (·[6]) mt.regs).trans run.si,?_,?_,?_⟩
  · exact (mt.mem.load (stack_input (by decide) (by decide))).trans run.fetch
  · exact (mt.mem.load (stack_input (by decide) (by decide))).trans (run.ret h.ret)
  · exact (run.frame.mono fun _ hp => hp.2).trans (mt.mem.mono fun _ hp => hp.1)

theorem AtExit.tables (h : AtExit i j x z) : Frame BootPT.area x.ram z.ram := by
  refine h.frame.mono fun _ hp => ⟨.inl (Direct.Inputs.tables hp),?_⟩
  unfold BootPT.area at hp
  unfold Window
  omega

theorem AtExit.guards (h : AtExit i j x z) : Frame SysTransition.GuardBytes x.ram z.ram :=
  h.frame.mono fun _ hp => guards_outside hp

theorem AtExit.current (h : AtExit i j x z) (caller : Caller i j x) :
    ramReadU32 z.ram lm.currentSlotAddr = i.val.toUInt32 :=
  (SysTransition.same_current h.guards).trans caller.slot

theorem AtExit.push (h : AtExit i j x z) :
    Trap.Cert 6 z (ProcessRun.ExitPushed z 0x123ff00 0x200d7d) :=
  .ofSlot (ProcessRun.exit_push h.pc h.sp ⟨by decide,by decide⟩ h.fetch)

structure AtSchedule (x z : View) : Prop where
  pc : z.pc = 0x201f30
  sp : z.regs[4] = 0x123ff48
  arg : z.regs[7] = 0x123ff50
  ret : memLoad z.ram 0x123ff48 64 = 0x20749b
  frame : Frame Trap.Inputs x.ram z.ram

theorem Scheduled.arrive (h : Scheduled x y) (mt : Trap.Matches y z) : AtSchedule x z := by
  refine ⟨mt.pc.trans h.pc,(congrArg (·[4]) mt.regs).trans h.sp,
    (congrArg (·[7]) mt.regs).trans h.arg,?_,?_⟩
  · exact (mt.mem.load (stack_input (by decide) (by decide))).trans h.ret
  · rw [← h.ram]
    exact mt.mem

theorem AtSchedule.tables (h : AtSchedule x z) : Frame BootPT.area x.ram z.ram :=
  h.frame.mono fun _ hp => .inl (Direct.Inputs.tables hp)

theorem AtSchedule.guards (h : AtSchedule x z) : Frame SysTransition.GuardBytes x.ram z.ram :=
  h.frame.mono fun _ hp => .inl (SysTransition.GuardBytes.input hp)

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
