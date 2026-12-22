import Kernel.Proofs.ProcessRunForkStackSites
import Kernel.Proofs.ProcessRunForkScan
import Kernel.Proofs.DwordCompareForkSlot
import Kernel.Proofs.ProcessRunFrame

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ip2013fd
slot_rule ProcessRun.ip201414
slot_rule ProcessRun.ip201415
slot_rule ProcessRun.ip201418
slot_rule ProcessRun.ip20141a
slot_rule ProcessRun.ip20141c
slot_rule ProcessRun.ip20141e
slot_rule ProcessRun.ip20141f
slot_rule ProcessRun.ip201422
slot_rule ProcessRun.ip201428
slot_rule ProcessRun.ip20142f
slot_rule ProcessRun.ip2015cb
slot_rule ProcessRun.ip2015cc
slot_rule ProcessRun.ip2015ce
slot_rule ProcessRun.ip2015d0
slot_rule ProcessRun.ip2015d2
slot_rule ProcessRun.ip2015d3

variable {rs : Regs} {m n : Ram} {x y : View} {p : Fin 16}

def pidFull (m : Ram) := 0x7ffffffe < (memLoad m 0x20d1f4 32).toNat

instance (m : Ram) : Decidable (pidFull m) := by unfold pidFull; infer_instance

structure ForkStart (rs : Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = if pidFull m then 0x2015db else 0x201414
  ax : y.regs[0] = 0xfffffffffffffff5
  keep : KeepsRegs [0] rs y.regs
  ram : y.ram = m

theorem fork_start (rs : Regs) (fl : Addr) (m : Ram) (p : Fin 16)
    (caller : rs[7] = entryAddr p) (can : memLoad m (fieldAddr p 712) 32 ≠ 0) :
    Cert 5 ⟨0x2013f0,rs,fl,m⟩ (ForkStart rs m) := by
  apply Cert.bind (m := 3) (forkCheck rs fl m p caller)
  rintro _ rfl
  unfold tested
  rw [ite_eq_right can]
  slot_step ip2013fd with []
  apply Cert.weaken (DwordCompare.forkPid _ _ _)
  rintro _ rfl
  refine ⟨rfl,by simp,?_,rfl⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep]

theorem fork_pid_full (rs : Regs) (fl : Addr) (m : Ram) (p : Fin 16)
    (caller : rs[7] = entryAddr p) (can : memLoad m (fieldAddr p 712) 32 ≠ 0)
    (sp : rs[4] = 0x123ff18) (ret : memLoad m 0x123ff18 64 = 0x200cae) (full : pidFull m) :
    Cert 6 ⟨0x2013f0,rs,fl,m⟩ (Denied rs m 0xfffffffffffffff5) := by
  apply Cert.bind (m := 1) (fork_start rs fl m p caller can)
  intro y h
  have pc := h.pc
  rw [ite_eq_left full] at pc
  have stack := (h.keep 4 (by decide) (by decide)).trans sp
  apply Cert.atPc pc
  refine Cert.retTo ip2015db 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [stack]
  · rw [stack,h.ram]
    exact ret
  apply Cert.done
  refine ⟨rfl,by simp [stack],by simpa using h.ax,?_,h.ram⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.2]
  exact h.keep j hj (by simp [keep.1])

def forkStack (rs : Regs) (m : Ram) :=
  memStore (memStore (memStore (memStore (memStore m
    0x123ff10 rs[5]) 0x123ff08 rs[15]) 0x123ff00 rs[14]) 0x123fef8 rs[12]) 0x123fef0 rs[3]

structure ForkSaved (rs : Regs) (m : Ram) : Prop where
  bx : memLoad m 0x123fef0 64 = rs[3]
  r12 : memLoad m 0x123fef8 64 = rs[12]
  r14 : memLoad m 0x123ff00 64 = rs[14]
  r15 : memLoad m 0x123ff08 64 = rs[15]
  bp : memLoad m 0x123ff10 64 = rs[5]
  ret : memLoad m 0x123ff18 64 = 0x200cae

theorem ForkSaved.frame (h : ForkSaved rs m) (fr : Frame (Window 0x123fef0 48) m n) : ForkSaved rs n := by
  have area : Inside (Window 0x123fef0 48) 0x123fef0 48 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ⟨(fr.load (n := 64) (a := 0x123fef0) (area.sub 0 8 (by decide))).trans h.bx,
    (fr.load (n := 64) (a := 0x123fef8) (area.sub 8 8 (by decide))).trans h.r12,
    (fr.load (n := 64) (a := 0x123ff00) (area.sub 16 8 (by decide))).trans h.r14,
    (fr.load (n := 64) (a := 0x123ff08) (area.sub 24 8 (by decide))).trans h.r15,
    (fr.load (n := 64) (a := 0x123ff10) (area.sub 32 8 (by decide))).trans h.bp,
    (fr.load (n := 64) (a := 0x123ff18) (area.sub 40 8 (by decide))).trans h.ret⟩

theorem fork_saved (rs : Regs) (ret : memLoad m 0x123ff18 64 = 0x200cae) :
    ForkSaved rs (forkStack rs m) := by
  constructor <;> direct_readback [forkStack]
  exact ret

theorem fork_stack_frame (rs : Regs) (m : Ram) :
    Frame (fun p => ¬ Window 0x123fef0 40 p) m (forkStack rs m) := by
  direct_frame [forkStack]

structure ForkPushed (rs : Regs) (m : Ram) (p : Fin 16) (y : View) : Prop where
  pc : y.pc = 0x201430
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123ff10
  parent : y.regs[3] = entryAddr p
  ax : y.regs[0] = 0xfffffffffffffff5
  r13 : y.regs[13] = rs[13]
  disp : y.regs[1] = 0xffffffffffffd1b0
  idx : y.regs[14] = 3
  ram : y.ram = forkStack rs m
  saved : ForkSaved rs y.ram

theorem fork_push (rs : Regs) (fl : Addr) (m : Ram) (p : Fin 16)
    (caller : rs[7] = entryAddr p) (can : memLoad m (fieldAddr p 712) 32 ≠ 0)
    (sp : rs[4] = 0x123ff18) (ret : memLoad m 0x123ff18 64 = 0x200cae) (space : ¬pidFull m) :
    Cert 15 ⟨0x2013f0,rs,fl,m⟩ (ForkPushed rs m p) := by
  apply Cert.bind (m := 10) (fork_start rs fl m p caller can)
  intro y h
  have pc := h.pc
  rw [ite_eq_right space] at pc
  have stack := (h.keep 4 (by decide) (by decide)).trans sp
  have bp := h.keep 5 (by decide) (by decide)
  have bx := h.keep 3 (by decide) (by decide)
  have r12 := h.keep 12 (by decide) (by decide)
  have r14 := h.keep 14 (by decide) (by decide)
  have r15 := h.keep 15 (by decide) (by decide)
  apply Cert.atPc pc
  slot_step ip201414 with [stack,bp,h.ram]
  · slot_guard []
  slot_step ip201415 with []
  slot_step ip201418 with [r15]
  · slot_guard []
  slot_step ip20141a with [r14]
  · slot_guard []
  slot_step ip20141c with [r12]
  · slot_guard []
  slot_step ip20141e with [bx]
  · slot_guard []
  slot_step ip20141f with []
  slot_step ip201422 with []
  slot_step ip201428 with []
  slot_step ip20142f with []
  apply Cert.done
  refine ⟨rfl,by simp,by simp,?_,?_,?_,by simp,by simp,rfl,fork_saved rs ret⟩
  · simpa using (h.keep 7 (by decide) (by decide)).trans caller
  · simpa using h.ax
  · simpa using h.keep 13 (by decide) (by decide)

structure ForkAtTarget (rs : Regs) (m : Ram) (p : Fin 16) (y : View) : Prop where
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123ff10
  parent : y.regs[3] = entryAddr p
  ax : y.regs[0] = 0xfffffffffffffff5
  r13 : y.regs[13] = rs[13]
  ram : y.ram = forkStack rs m
  saved : ForkSaved rs y.ram
  choice : y.pc = 0x2015cb ∨
    (y.pc = 0x201455 ∧ ∃ i : Fin 16, 3 ≤ i.val ∧ y.regs[14] = bump i.val ∧
      memLoad m (fieldAddr i 688) 32 = 0)

theorem fork_to_target (rs : Regs) (fl : Addr) (m : Ram) (p : Fin 16)
    (caller : rs[7] = entryAddr p) (can : memLoad m (fieldAddr p 712) 32 ≠ 0)
    (sp : rs[4] = 0x123ff18) (ret : memLoad m 0x123ff18 64 = 0x200cae) (space : ¬pidFull m) :
    Cert (15 + (scanCost (forkStack rs m) 13 0 + 2))
      ⟨0x2013f0,rs,fl,m⟩ (ForkAtTarget rs m p) := by
  apply Cert.bind (fork_push rs fl m p caller can sp ret space)
  intro x hx
  have scan := forkSelect hx.pc hx.disp hx.idx
  rw [hx.ram] at scan
  apply Cert.weaken scan
  intro y h
  refine ⟨(h.keep 4 (by decide) (by decide)).trans hx.sp,
    (h.keep 5 (by decide) (by decide)).trans hx.bp,
    (h.keep 3 (by decide) (by decide)).trans hx.parent,
    (h.keep 0 (by decide) (by decide)).trans hx.ax,
    (h.keep 13 (by decide) (by decide)).trans hx.r13,h.ram.trans hx.ram,h.ram.symm ▸ hx.saved,?_⟩
  rcases h.choice with done | ⟨pc,i,hi,idx,free⟩
  · exact .inl done
  · refine .inr ⟨pc,i,hi,idx,?_⟩
    have roles : Frame RoleBytes m x.ram := by
      rw [hx.ram]
      apply (fork_stack_frame rs m).mono
      rintro q ⟨j,hj⟩ bad
      unfold Window at hj bad
      omega
    exact (roles.load (n := 32) (role_inside i (off := 688) (by decide) (by decide))).symm.trans free

structure ForkReturn (rs : Regs) (m : Ram) (result : Addr) (y : View) : Prop where
  pc : y.pc = 0x200cae
  sp : y.regs[4] = 0x123ff20
  ax : y.regs[0] = result
  bx : y.regs[3] = rs[3]
  bp : y.regs[5] = rs[5]
  r12 : y.regs[12] = rs[12]
  r13 : y.regs[13] = rs[13]
  r14 : y.regs[14] = rs[14]
  r15 : y.regs[15] = rs[15]
  ram : y.ram = m

theorem fork_return (pc : x.pc = 0x2015cb) (sp : x.regs[4] = 0x123fef0)
    (r13 : x.regs[13] = rs[13]) (h : ForkSaved rs x.ram) :
    Cert 6 x (ForkReturn rs x.ram x.regs[0]) := by
  apply Cert.atPc pc
  slot_step ip2015cb with [sp]
  · slot_guard []
  slot_step ip2015cc with []
  · slot_guard []
  slot_step ip2015ce with []
  · slot_guard []
  slot_step ip2015d0 with []
  · slot_guard []
  slot_step ip2015d2 with []
  · slot_guard []
  refine Cert.retTo ip2015d3 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · exact h.ret
  apply Cert.done
  refine ⟨rfl,by simp,by simp,?_,?_,?_,?_,?_,?_,rfl⟩
  · simpa using h.bx
  · simpa using h.bp
  · simpa using h.r12
  · simpa using r13
  · simpa using h.r14
  · simpa using h.r15

theorem ForkAtTarget.exhausted (h : ForkAtTarget rs m p x) (pc : x.pc = 0x2015cb) :
    Cert 6 x (ForkReturn rs (forkStack rs m) 0xfffffffffffffff5) := by
  have back := fork_return pc h.sp h.r13 h.saved
  rw [h.ram,h.ax] at back
  exact back

end Kernel.Proofs.Direct.SlotModel.ProcessRun
