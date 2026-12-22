import Kernel.Proofs.AssemblySliceLater
import Kernel.Proofs.BorrowFormsPollFault

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll

theorem work_input {q : Addr} (lo : 0x20d1f0 ≤ q.toNat) (hi : q.toNat < 0x62a9f0) : Inputs q :=
  Workspace.input (.inl ⟨lo,hi⟩)

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.Borrow.Poll (buffer count timeout)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h : PlatformState} {j n k l : Nat} {i : Fin 16} {ip : Addr} {x y : View}

structure PollAt (i : Fin 16) (v : View) : Prop where
  pc : v.pc = 0x208680
  top : v.regs[4] = 0x123ff18
  proc : v.regs[7] = Schedule.procAddr i
  buf : v.regs[6] = buffer v
  cnt : v.regs[2] = count v
  tim : v.regs[1] = timeout v
  word : memLoad v.ram 0x123ff18 64 = 0x200cae

theorem saved_field {u v : View} (r7 : u.regs[7] = Schedule.procAddr i)
    (r7' : v.regs[7] = Schedule.procAddr i) {off : Nat} (fit : off + 8 ≤ 912)
    (fr : Frame (fun q => 0x20d210 + 912 * i.val + off ≤ q.toNat ∧
      q.toNat < 0x20d210 + 912 * i.val + off + 8) u.ram v.ram) :
    SlotModel.SysTransition.saved v off = SlotModel.SysTransition.saved u off := by
  unfold SlotModel.SysTransition.saved
  rw [r7,r7']
  have e : (Schedule.procAddr i + bump off).toNat = 0x20d210 + 912 * i.val + off :=
    Direct.ProcessRun.field_nat i (by omega)
  have := i.isLt
  exact fr.load ⟨by rw [e]; omega,by rw [e]; omega,fun _ lo hi => ⟨by rw [e] at lo; omega,
    by rw [e] at hi; omega⟩⟩

theorem pollEntry (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y 30 0x200cae x) (mt : Matches x (view h)) :
    PollAt i (view h) := by
  have st0 : SlotModel.Borrow.Poll.Stack 0x123ff18 := ⟨by decide,by decide⟩
  obtain ⟨a6,a2,a1,_,a7⟩ := SlotModel.Borrow.Poll.args hd
  have y7 : y.regs[7] = Schedule.procAddr i := fresh.proc
  have x7 : x.regs[7] = Schedule.procAddr i := a7.trans y7
  have h7 : (view h).regs[7] = Schedule.procAddr i := by rw [mt.regs]; exact x7
  have push : Frame (SlotModel.Borrow.Poll.offStack 0x123ff18) y.ram x.ram := by
    rw [hd.mem]; exact SlotModel.Borrow.Poll.pushed_frame st0 fresh.spAt
  have fld : ∀ off, off + 8 ≤ 912 →
      SlotModel.SysTransition.saved (view h) off = SlotModel.SysTransition.saved y off := by
    intro off fit
    have := i.isLt
    refine saved_field y7 h7 fit ?_
    intro q hq
    have t0 : (0x123ff18 : Addr).toNat = 0x123ff18 := rfl
    have inp := SlotModel.Borrow.Poll.work_input (q := q) (by omega) (by omega)
    exact (mt.mem q inp).trans
      (push q (by unfold SlotModel.Borrow.Poll.offStack Window; rw [t0]; omega))
  have sp : (view h).regs[4] = 0x123ff18 := by
    rw [mt.regs,hd.keep 4 (by decide) (by decide)]
    exact fresh.spAt
  refine ⟨mt.pc.trans hd.pc,sp,h7,?_,?_,?_,?_⟩
  · rw [mt.regs,a6]; exact (fld 0x248 (by decide)).symm
  · rw [mt.regs,a2]; exact (fld 0x250 (by decide)).symm
  · rw [mt.regs,a1]; exact (fld 0x258 (by decide)).symm
  · have word := hd.word
    rw [hd.keep 4 (by decide) (by decide),fresh.spAt] at word
    exact (mt.mem.load (by direct_bounds)).trans word

end Kernel.Proofs.Direct.RunGuardCold.Fresh
