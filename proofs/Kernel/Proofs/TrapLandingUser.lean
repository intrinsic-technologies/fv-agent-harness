import Kernel.Proofs.TrapLandingCopy
import Kernel.Proofs.TrapLandingReady
import Kernel.Proofs.TrapLandingDispatch

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform UserFault
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def OffStack (p : Addr) := Inputs p ∧ ¬ Window 0x123ff48 184 p

structure Arrived (v : Int) (x y : View) : Prop where
  pc : y.pc = 0x200d00
  sp : y.regs[4] = 0x123ff48
  arg : y.regs[7] = 0x123ff50
  keep : KeepsRegs [4,7] x.regs y.regs
  frame : Frame OffStack x.ram y.ram
  ret : memLoad y.ram 0x123ff48 64 = 0x20749b
  number : memLoad y.ram 0x123ffc8 64 = vector v
  error : memLoad y.ram 0x123ffd0 64 = errorSlot v x.ram

variable {x y z : View} {v : Int} {b : PlatformState}

theorem Handler.arrived (h : Handler v x y) : Arrived v x y := by
  refine ⟨h.pc,h.sp,h.arg,h.keep,h.frame.mono ?_,h.ret,h.number,h.error⟩
  intro p hp
  have off := hp.2
  unfold Window at *
  omega

theorem Arrived.matches (h : Arrived v x y) (m : Trap.Matches y z) : Arrived v x z := by
  have mem := m.ordinary.mem
  refine ⟨m.pc.trans h.pc,by rw [m.regs,h.sp],by rw [m.regs,h.arg],
    m.regs.symm ▸ h.keep,h.frame.trans (mem.mono fun _ hp => hp.1),
    Eq.trans (mem.load ?_) h.ret,Eq.trans (mem.load ?_) h.number,Eq.trans (mem.load ?_) h.error⟩
  all_goals direct_bounds

theorem Arrived.ofCopy (h : Arrived 1 y z) (regs : y.regs = x.put 4 0x123ffd8)
    (ram : y.ram = Debug.copied x) : Arrived 1 x z := by
  refine ⟨h.pc,h.sp,h.arg,?_,?_,h.ret,h.number,h.error⟩
  · apply KeepsRegs.trans _ h.keep
    intro j hj keep
    simp at keep
    rw [regs]
    simp [View.put,Ne.symm keep.1]
  · apply Frame.trans _ h.frame
    rw [ram]
    apply (Debug.copy_frame x).mono
    intro p hp
    obtain ⟨inp,off⟩ := hp
    unfold Inputs Direct.Workspace InitialArg inData BootPT.area inBSS ModuleInput at inp
    unfold Window at *
    omega

theorem debug_dispatch (h : Hardware 1) (pc : x.pc = 0x2071f0) (sp : x.regs[4] = 0x121ffd8)
    (cs : WordAt x.ram 0x121ffe0 0x2b) : Trap.Cert 39 x (Arrived 1 x) := by
  apply (Debug.enter_user pc sp cs).bind (m := 23)
  rintro y ⟨ip,regs,ram⟩
  have stack : y.regs[4] = 0x123ffd8 := by rw [regs]; simp [View.put]
  have sel : memLoad y.ram 0x123ffe0 8 = 0x2b := by
    rw [ram]
    exact Debug.low (Debug.copied_cs cs)
  exact Trap.Cert.ofSlot ((dispatch h ip stack sel).weaken fun _ r => r.arrived.ofCopy regs ram)

def cost (v : Int) := if v = 1 then 39 else stubSteps v + 20

theorem cost_pos (v : Int) : 0 < cost v := by
  unfold cost
  split <;> omega

theorem user_entry {d : Payload} (h : Hardware v)
    (pc : x.pc = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries (index v h)) (sp : x.regs[4] = UserRun.trapRsp v)
    (db : d.debug = (v == 1)) (cs : d.cs = 0x2b) (sv : Saved d x.ram) :
    Trap.Cert (cost v) x (Arrived v x) := by
  by_cases one : v = 1
  · subst v
    have sel := sv.cs
    simp only [Payload.pos,db,cs,beq_self_eq_true,↓reduceIte] at sel
    exact debug_dispatch h pc sp sel
  · have ip : x.pc = stubPc v h := by rw [stubPc,ite_eq_right one,pc]
    have stack : x.regs[4] = stubSp v := by
      rw [sp,UserRun.trapRsp,ite_eq_right one]
      rfl
    have sel := sv.user cs (db.trans (beq_eq_false_iff_ne.mpr one))
    rw [cost,ite_eq_right one]
    exact Trap.Cert.ofSlot ((dispatch h ip stack sel).weaken fun _ hh => hh.arrived)

theorem user_saved (h : UserRun.UserSaved b) :
    ∃ v, Hardware v ∧ Trap.Cert (cost v) (view b) (Arrived v (view b)) := by
  obtain ⟨v,hv,d,u,pc,sp,db,cs,_,fr⟩ := h
  exact ⟨v,hv,user_entry hv pc sp db cs (saved fr)⟩

end Kernel.Proofs.Direct.SlotModel.TrapLanding
