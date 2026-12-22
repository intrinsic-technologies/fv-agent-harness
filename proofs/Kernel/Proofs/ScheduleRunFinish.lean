import Kernel.Proofs.ScheduleRunMode
import Kernel.Proofs.ProcessRunFrame

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def OutsideRestore (i : Fin 16) (p : Addr) :=
  OutsideTF stackTF p ∧ ¬Window (modeAddr i).toNat 4 p

structure Restored (i : Fin 16) (ret : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = stackTF
  mode : y.regs[0] = (memLoad x.ram (modeAddr i) 32).setWidth 64
  reset : memLoad y.ram (modeAddr i) 32 = 0
  words : ∀ j, j < 22 → WordAt y.ram (cell stackTF j) (memLoad x.ram (cell (procTF i) j) 64)
  frame : Frame (OutsideRestore i) x.ram y.ram

variable {x y z : View} {i : Fin 16} {ret : Addr}

theorem outside_stack (i : Fin 16) : Inside (OutsideTF stackTF) (modeAddr i) 4 := by
  unfold Inside OutsideTF Window stackTF
  rw [mode_nat]
  simp only [BitVec.reduceToNat]
  exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

theorem Consumed.frame (h : Consumed i x y) :
    Frame (fun p => ¬Window (modeAddr i).toNat 4 p) x.ram y.ram := by
  have := mode_nat i
  rw [h.ram]
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega) fun _ hp lo hi => hp ⟨lo,hi⟩

theorem post_copy (h : Restoring i x 22 y) (c : Consumed i y z) :
    z.regs[0] = (memLoad x.ram (modeAddr i) 32).setWidth 64 ∧
    memLoad z.ram (modeAddr i) 32 = 0 ∧
    (∀ j, j < 22 → WordAt z.ram (cell stackTF j) (memLoad x.ram (cell (procTF i) j) 64)) ∧
    Frame (OutsideRestore i) x.ram z.ram := by
  refine ⟨?_,?_,?_,(h.copy.frame.mono fun _ hp => hp.1).trans (c.frame.mono fun _ hp => hp.2)⟩
  · rw [c.mode,h.copy.frame.load (n := 32) (outside_stack i)]
  · rw [c.ram]
    exact read_back _ _ _ rfl (by decide)
  · intro j hj
    have stable : Inside (fun p => ¬Window (modeAddr i).toNat 4 p) stackTF 176 := by
      have := mode_nat i
      unfold Inside stackTF Window
      simp only [BitVec.reduceToNat]
      exact ⟨by omega,by omega,fun _ _ _ => by omega⟩
    exact (h.copy.words j hj).frame c.frame (stable.sub (8*j) 8 (by omega)).byte

theorem finish_restore (h : Restoring i x 22 y) (r12 : x.regs[12] = stride i)
    (sp : x.regs[4] = 0x123ff20) (rd : memLoad x.ram 0x123ff48 64 = ret)
    (low : ret.toNat < 2^30) : Cert 8 y (Restored i ret x) := by
  have ip := h.pc.trans (ite_eq_left rfl)
  refine (consume ip ((h.keep 12 (by decide) (by decide)).trans r12)).bind (m := 6) fun z c => ?_
  obtain ⟨mode,reset,words,frame⟩ := post_copy h c
  have caller : memLoad z.ram 0x123ff48 64 = ret := by
    refine (frame.load ?_).trans rd
    unfold Inside OutsideRestore OutsideTF Window stackTF
    rw [mode_nat]
    simp only [BitVec.reduceToNat]
    exact ⟨by omega,by omega,fun _ _ _ => by omega⟩
  have stack := c.sp.trans ((h.keep 4 (by decide) (by decide)).trans sp)
  refine (unwind c.pc stack caller low).weaken fun t r => ?_
  refine ⟨r.pc,r.sp,r.mode.trans mode,?_,?_,?_⟩
  · rw [r.ram,reset]
  · rw [r.ram]
    exact words
  · rw [r.ram]
    exact frame

theorem schedule_return (pc : x.pc = 0x201fc1) (r12 : x.regs[12] = stride i)
    (tf : x.regs[3] = stackTF) (sp : x.regs[4] = 0x123ff20)
    (rd : memLoad x.ram 0x123ff48 64 = ret) (low : ret.toNat < 2^30) :
    Cert 121 x (Restored i ret x) :=
  (restore_tf pc r12 tf).bind (m := 8) fun _ h => finish_restore h r12 sp rd low

theorem Restored.roles (h : Restored i ret x y) : Frame ProcessRun.RoleBytes x.ram y.ram := by
  refine h.frame.mono ?_
  rintro p ⟨j,hp⟩
  unfold OutsideRestore OutsideTF Window stackTF
  rw [mode_nat]
  unfold Window at hp
  simp only [BitVec.reduceToNat]
  by_cases same : i.val = j.val <;> omega

theorem Restored.tables (h : Restored i ret x y) : Frame BootPT.area x.ram y.ram := by
  refine h.frame.mono ?_
  unfold OutsideRestore OutsideTF Window stackTF BootPT.area
  rw [mode_nat]
  simp only [BitVec.reduceToNat]
  intros
  omega

theorem Restored.rax (h : Restored i ret x y) :
    memLoad y.ram 0x123ffc0 64 = memLoad x.ram (procTF i + 112) 64 :=
  (h.words 14 (by decide)).read

theorem Restored.preserved_rax (h : Restored i ret x y) (j : Fin 16) :
    memLoad y.ram (procTF j + 112) 64 = memLoad x.ram (procTF j + 112) 64 := by
  apply h.frame.load
  have base := procTF_nat j
  have off : (procTF j + 112).toNat = (procTF j).toNat + 112 :=
    addr_sum (procTF j) 112 (by omega)
  unfold Inside OutsideRestore OutsideTF Window stackTF
  rw [mode_nat,off]
  simp only [BitVec.reduceToNat]
  exact ⟨by omega,by omega,fun _ _ _ => by by_cases same : i.val = j.val <;> omega⟩

theorem Restored.loaded {entry sp : Addr} (h : Restored i ret x y)
    (ctx : RoleLoader.Context x.ram i entry sp) :
    y.regs[0] = 1 ∧ ∀ j, j < 22 → WordAt y.ram (cell stackTF j) (RoleLoader.initialWord entry sp j) := by
  refine ⟨?_,fun j hj => ?_⟩
  · have eq : memLoad x.ram (modeAddr i) 32 = 1 := ctx.mode
    rw [h.mode,eq]
    rfl
  · rw [← ctx.words j hj]
    exact h.words j hj

end Kernel.Proofs.Direct.SlotModel.Schedule
