import Kernel.Proofs.NicAdminGetcwdFrame
import Kernel.Proofs.NicAdminGetcwdLevel
import Kernel.Proofs.PrepParamsExit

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

def setupRam (rs : Direct.ProcessRun.Regs) (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (getcwdFrameRam rs m) 0x123fed0 rs[2]) 0x123fec8 rs[7])
    0x123fec0 rs[6]) 0x123fed8 (0xff : Addr)

theorem testNZ' (af : Bool) (a : BitVec 32) : condHolds (5#4) (testSpec af a a) = !(a == 0) := by
  change (!(a &&& a == 0)) = _
  rw [BitVec.and_self]

theorem testNZ (af : Bool) (a : BitVec 32) : condHolds 5 (testSpec af a a) = !(a == 0) := by
  change (!(a &&& a == 0)) = _
  rw [BitVec.and_self]

theorem subdirSetup (rs : Direct.ProcessRun.Regs) (m : Ram) {c : BitVec 32} {y : View}
    (h : GetcwdFramed rs m c y) (nz : c ≠ 0) :
    SysTransition.History.Safe.Proof 12 y (fun z => LoopHead c 0xff 256 z ∧ z.ram = setupRam rs m ∧
      KeepsRegs [0,1,3,4,5,14,15] rs z.regs) := by
  obtain ⟨pc,regs,fl,ram⟩ := y
  obtain ⟨hpc,hsp,hbp,hcwd,hpos,keep,hmem⟩ := h
  dsimp only at hpc hsp hbp hcwd hpos keep hmem
  subst hpc hmem
  have rdx : regs[2] = rs[2] := keep 2 (by decide) (by decide)
  have rsi : regs[6] = rs[6] := keep 6 (by decide) (by decide)
  have rdi : regs[7] = rs[7] := keep 7 (by decide) (by decide)
  have cz : (c == 0) = false := beq_eq_false_iff_ne.mpr nz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204ec5 rfl sameMx) with [hcwd,Direct.PrepMap.test32]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204ec7 rfl sameMx)
    0x204ed6 0x204ec9 (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x204ed6) ?ip1 ?go1
  case ip1 =>
    simp only [StatusFlags.ofRFLAGS_store]
    try simp only [trunc_zext]
    try simp only [testNZ]
    try simp only [testNZ']
    simp
    exact nz
  case go1 =>
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204ed6 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204edd rfl sameMx) with [hcwd,Direct.PrepMap.test32]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204edf rfl sameMx) with
    [Direct.Form.setByte,Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ip204ee2 rfl sameMx)
    0x204fc0 0x204ee8 (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x204ee8) ?ip2 ?go2
  case ip2 =>
    simp only [StatusFlags.ofRFLAGS_store]
    try simp only [trunc_zext]
    try simp only [testSelf]
    try simp only [testSelf']
    simp
    exact nz
  case go2 =>
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204ee8 rfl sameMx) with [hbp,rdx]
  · slot_guard [hbp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204eec rfl sameMx) with [hbp,rdi]
  · slot_guard [hbp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204ef0 rfl sameMx) with [hbp,rsi]
  · slot_guard [hbp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204ef4 rfl sameMx) with [Direct.Form.imm32X]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204efa rfl sameMx) with [hbp,hpos]
  · slot_guard [hbp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204efe rfl sameMx) with [Direct.Form.nop2]
  all_goals try direct_normalize
  all_goals try (first | exact trivial | trivial)
  apply AvoidCert.done
  refine ⟨⟨rfl,by simp [hcwd],by simp [hpos],by simp [hsp],by simp [hbp],by simp,?_⟩,
    by simp [setupRam],?_⟩
  · simp [testSelf',setccSpec,Kernel.Proofs.KernelObjects.Ramfs.low8_mergeGPR]
    exact nz
  · intro t ht kt
    simp at kt
    obtain ⟨h0,h1,h3,h4,h5,h14,h15⟩ := kt
    have := keep t ht (by simp; omega)
    simp [Ne.symm h0,Ne.symm h3,Ne.symm h15,this]

end Kernel.Proofs.Direct.SlotModel.ProcessRun
