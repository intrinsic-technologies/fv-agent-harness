import Kernel.Proofs.RandomRunStack
import Kernel.Proofs.RandomRunControl
import Kernel.Proofs.RandomRunScatter
import Kernel.Proofs.RandomRunGather
import Kernel.Proofs.RandomRunOutput
import Kernel.Proofs.NicExecForms

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem ip2068cd : Site 0x2068cd (Form.subImm32 0x48 0xec 168) :=
  ⟨Form.subImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,Form.subImm32_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

structure BlockCall (ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x2068c0
  sp : x.regs[4] = 0x123fe98
  ptr : x.regs[6] = 0x123fea0
  target : memLoad x.ram 0x123fe98 64 = ret
  low : ret.toNat < 2^30

def blockBase (x : View) : View := {x with ram := UserCopy.saved 0x123fe68 x}

def outsideBlock (p : Addr) := ¬Window 0x123fdc0 216 p ∧ outsideOutput p

structure BlockReturn (x : View) (ret : Addr) (y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = 0x123fea0
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[14]
  r15 : y.regs[15] = x.regs[15]
  frame : Frame outsideBlock x.ram y.ram

variable {x y z : View} {ret : Addr}

theorem allocate (call : BlockCall ret x) (h : UserCopy.Pushed 0x2068c0 0x123fe68 x y) :
    Cert 1 y (fun t => t.pc = 0x2068d4 ∧ t.regs[4] = 0x123fdc0 ∧
      t.regs[5] = 0x123fe90 ∧ t.regs[6] = 0x123fea0 ∧ t.ram = (blockBase x).ram) := by
  have ip : y.pc = 0x2068cd := h.pc
  have ptr := (h.regs 6 (by decide) (by decide)).trans call.ptr
  apply Cert.atPc ip
  reg_step ip2068cd with [Form.subImm32,Form.sub_value,h.sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,h.mem⟩
  · simp
  · simp [h.bp]
  · simp [ptr]

theorem beginBlock (call : BlockCall ret x) : Cert 165 x (Round (blockBase x) 0) := by
  refine (saveBlock call.pc call.sp).bind (m := 158) fun _ hp => ?_
  refine (allocate call hp).bind (m := 157) fun t ht => ?_
  obtain ⟨pc,sp,bp,ptr,mem⟩ := ht
  refine (blockInit pc sp bp ptr).bind (m := 24) fun u hu => ?_
  have state : Mixing (blockBase x) (memLoad u.ram 0x123fe0c 32) 0x206954 u := by
    refine ⟨⟨hu.ip,hu.sp,hu.bp,hu.ptr,?_⟩,rfl⟩
    rw [← mem]; exact hu.frame
  exact (scatter state).bind fun _ h => startCount h.toBlockState

theorem restoreBlock (call : BlockCall ret x) (h : ReadyOutput (blockBase x) y)
    (out : Produced y z) : Cert 7 z (BlockReturn x ret) := by
  have locals : Frame (Window 0x123fe68 56) (blockBase x).ram z.ram := by
    refine (h.frame.mono ?_).trans (out.frame.mono ?_)
    · intro p hp
      unfold outsideLocals Window at *
      omega
    · intro p hp
      unfold outsideOutput Window at *
      omega
  have saved := (UserCopy.saved_words (x := x) blockStack call.target).frame blockStack locals
  have frame : Frame outsideBlock x.ram z.ram := by
    refine ((UserCopy.saved_frame blockStack x).mono ?_).trans
      ((h.frame.mono ?_).trans (out.frame.mono fun _ g => g.2))
    · intro p hp
      change ¬Window 0x123fe68 48 p
      have disj := hp.1
      unfold Window at *
      omega
    · intro p hp
      have disj := hp.1
      unfold outsideLocals Window at *
      omega
  apply (UserCopy.restoreAt blockPop out.pc out.sp blockStack call.low saved).weaken
  intro u hu
  refine ⟨hu.pc,hu.sp,hu.bx,hu.bp,hu.r12,hu.r13,hu.r14,hu.r15,?_⟩
  rw [hu.mem]; exact frame

theorem endBlock (call : BlockCall ret x) (h : Round (blockBase x) 10 y) :
    Cert 129 y (BlockReturn x ret) := by
  have state : Mixing (blockBase x) (memLoad y.ram 0x123fe0c 32) 0x206b30 y :=
    ⟨h.toBlockState,rfl⟩
  refine (gather state).bind (m := 107) fun _ hg => ?_
  refine (readyOutput hg.toBlockState).bind (m := 104) fun _ ho => ?_
  exact (output ho.ip ho.index ho.dest ho.sp ho.bp).bind fun _ g => restoreBlock call ho g

end Kernel.Proofs.Direct.RandomRun
