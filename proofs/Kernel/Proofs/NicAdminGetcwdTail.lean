import Kernel.Proofs.NicAdminGetcwdLevelExit

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

structure TailAt (np S P U : Addr) (y : View) : Prop where
  pc : y.pc = 0x204fc9
  sp : y.regs[4] = 0x123feb0
  bp : y.regs[5] = 0x123ff10
  size : y.regs[2] = S
  user : y.regs[6] = U
  proc : y.regs[7] = P
  posw : memLoad y.ram 0x123fed8 64 = np

structure CallAt (np P U : Addr) (y z : View) : Prop where
  pc : z.pc = 0x205b90
  sp : z.regs[4] = 0x123fea8
  bp : z.regs[5] = 0x123ff10
  len : z.regs[1] = 0x100 - np
  src : z.regs[2] = np + 0x629300
  count : z.regs[13] = 0x100 - np
  user : z.regs[6] = U
  proc : z.regs[7] = P
  keep : KeepsRegs [0,1,2,4,13] y.regs z.regs
  mem : z.ram = memStore y.ram 0x123fea8 (0x204ff2 : Addr)

theorem tailCall {np S P U : Addr} {y : View} (h : TailAt np S P U y)
    (fits : (0x100 - np : Addr).toNat ≤ S.toNat) :
    SysTransition.History.Safe.Proof 9 y (CallAt np P U y) := by
  have sp := h.sp
  have bp := h.bp
  have pw : memLoad y.ram (19136216#64) 64 = np := h.posw
  have ea38 : y.regs[5] + 18446744073709551560#64 = 0x123fed8 := by rw [bp]; rfl
  have na : condHolds 7 (cmpSpec (0x100#64 - np) S) = false := notAbove _ _ fits
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fc9 rfl sameMx) with [Direct.Form.imm32X]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fcf rfl sameMx) with
    [bp,ea38,pw,Direct.Form.subLoad64,Direct.Form.sub_value]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fd3 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fda rfl sameMx) with [h.size]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204fdd rfl sameMx)
    0x205000 0x204fdf (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x204fdf) ?ip ?go
  case ip =>
    simp only [StatusFlags.ofRFLAGS_store]
    rw [na]
    rfl
  case go =>
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fdf rfl sameMx) with [bp,ea38,pw]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fe3 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fea rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fed rfl sameMx) with [sp,SlotModel.Form.call]
  · slot_guard [sp,View.sp,View.reg]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨by simp,by simp,by simp [bp],by simp,by simp,by simp,by simp [h.user],by simp [h.proc],?_,by simp⟩
  intro t ht kt
  simp at kt
  obtain ⟨h0,h1,h2,h4,h13⟩ := kt
  simp [Ne.symm h0,Ne.symm h1,Ne.symm h2,Ne.symm h4,Ne.symm h13]

theorem tailEinval {np S P U : Addr} {y : View} (h : TailAt np S P U y)
    (small : S.toNat < (0x100 - np : Addr).toNat) :
    SysTransition.History.Safe.Proof 5 y (fun z => z.pc = 0x205000 ∧ z.regs[4] = 0x123feb0 ∧
      z.regs[5] = 0x123ff10 ∧ z.regs[0] = 0xffffffffffffffea ∧ z.ram = y.ram) := by
  have bp := h.bp
  have pw : memLoad y.ram (19136216#64) 64 = np := h.posw
  have ea38 : y.regs[5] + 18446744073709551560#64 = 0x123fed8 := by rw [bp]; rfl
  have ab : condHolds 7 (cmpSpec (0x100#64 - np) S) = true := above _ _ small
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fc9 rfl sameMx) with [Direct.Form.imm32X]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fcf rfl sameMx) with
    [bp,ea38,pw,Direct.Form.subLoad64,Direct.Form.sub_value]
  · slot_guard [bp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fd3 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fda rfl sameMx) with [h.size]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204fdd rfl sameMx)
    0x205000 0x204fdf (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x205000) ?ip ?go
  case ip =>
    simp only [StatusFlags.ofRFLAGS_store]
    rw [ab]
    rfl
  case go =>
  all_goals try direct_normalize
  apply AvoidCert.done
  exact ⟨rfl,by simp [h.sp],by simp [bp],by simp,rfl⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
