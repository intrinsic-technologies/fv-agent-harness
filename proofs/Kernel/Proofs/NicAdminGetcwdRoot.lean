import Kernel.Proofs.NicAdminGetcwdFrame
import Kernel.Proofs.KernelObjects.Ramfs.Addresses

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

theorem rootTestZ {n : Nat} (af : Bool) (a b : BitVec n) :
    condHolds 4 (testSpec af a b) = (a &&& b == 0) := rfl

theorem rootTestNZ {n : Nat} (af : Bool) (a b : BitVec n) :
    condHolds 5 (testSpec af a b) = !(a &&& b == 0) := rfl

theorem rootTestZ' {n : Nat} (af : Bool) (a b : BitVec n) :
    condHolds (4#4) (testSpec af a b) = (a &&& b == 0) := rfl

theorem rootTestNZ' {n : Nat} (af : Bool) (a b : BitVec n) :
    condHolds (5#4) (testSpec af a b) = !(a &&& b == 0) := rfl

theorem rootNotAbove (v : Addr) (big : 2 ≤ v.toNat) :
    condHolds 7 (cmpSpec (2#64) v) = false := by
  by_cases lt : 2 < v.toNat
  · have cf : (cmpSpec (2#64) v).CF = true := by
      change decide ((2#64).toNat < v.toNat) = true
      exact decide_eq_true lt
    rw [condHolds_7,cf]
    rfl
  · have eq : v = 2 := BitVec.eq_of_toNat_eq (by simp; omega)
    have zf : (cmpSpec (2#64) v).ZF = true := by
      change ((2#64) - v == 0) = true
      rw [eq]
      rfl
    rw [condHolds_7,zf]
    simp

theorem bl_byte (x : View) : Direct.Form.ImmMode.legacy.byte 0xc3 x = x.regs[3].setWidth 8 := rfl

def getcwdRootRam (rs : Direct.ProcessRun.Regs) (m : Ram) : Ram :=
  memStore (memStore (memStore (getcwdFrameRam rs m) 0x6293fe (0x2f : BitVec 8))
    0x123fed8 (0xfe : Addr)) 0x123fea8 (0x204ff2 : Addr)

structure GetcwdRootCall (rs : Direct.ProcessRun.Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x205b90
  sp : y.regs[4] = 0x123fea8
  bp : y.regs[5] = 0x123ff10
  len : y.regs[1] = 2
  src : y.regs[2] = 0x6293fe
  count : y.regs[13] = 2
  user : y.regs[6] = rs[6]
  proc : y.regs[7] = rs[7]
  keep : KeepsRegs [0,1,2,3,4,5,13,14] rs y.regs
  mem : y.ram = getcwdRootRam rs m

theorem getcwdRootCall (rs : Direct.ProcessRun.Regs) (m : Ram) {y : View}
    (h : GetcwdFramed rs m 0 y) (big : 2 ≤ rs[2].toNat) :
    SysTransition.History.Safe.Proof 20 y (GetcwdRootCall rs m) := by
  obtain ⟨pc,regs,fl,ram⟩ := y
  obtain ⟨hpc,hsp,hbp,hcwd,hpos,keep,hmem⟩ := h
  dsimp only at hpc hsp hbp hcwd hpos keep hmem
  subst hpc hmem
  have rdx : regs[2] = rs[2] := keep 2 (by decide) (by decide)
  have rsi : regs[6] = rs[6] := keep 6 (by decide) (by decide)
  have rdi : regs[7] = rs[7] := keep 7 (by decide) (by decide)
  have zero : regs[1] = 0 := by rw [hcwd]; rfl
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204ec5 rfl sameMx) with [zero,Direct.PrepMap.test32]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204ec7 rfl sameMx)
    0x204ed6 0x204ec9 (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x204ec9) ?ip1 ?go1
  case ip1 =>
    simp only [StatusFlags.ofRFLAGS_store]
    try simp only [rootTestZ]
    try simp only [rootTestZ']
    try simp only [rootTestNZ]
    try simp only [rootTestNZ']
    first
      | (simp; done)
      | simp [setccSpec]
  case go1 =>
  refine storeRip8 (stamp _ _ SlotModel.ProcessRun.ip204ec9 rfl sameMx) 0x6293fe 0x204ed0
    (by decide +kernel) (by decide) rfl
    ⟨by decide,by decide,fun p lo hi => by
      unfold SlotModel.Workspace
      left
      simp only [BitVec.reduceToNat] at lo hi
      omega⟩
    (SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)) ?_
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204ed0 rfl sameMx) with [Direct.Form.imm32X]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204ed6 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204edd rfl sameMx) with [zero,Direct.PrepMap.test32]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204edf rfl sameMx) with
    [Direct.Form.setByte,Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ip204ee2 rfl sameMx)
    0x204fc0 0x204ee8 (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x204fc0) ?ip2 ?go2
  case ip2 =>
    simp only [StatusFlags.ofRFLAGS_store]
    try simp only [rootTestZ]
    try simp only [rootTestZ']
    try simp only [rootTestNZ]
    try simp only [rootTestNZ']
    first
      | (simp; done)
      | simp [setccSpec]
  case go2 =>
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fc0 rfl sameMx) with [hbp]
  · slot_guard [hbp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fc4 rfl sameMx) with
    [Direct.Form.testF6,bl_byte,Kernel.Proofs.KernelObjects.Ramfs.low8_mergeGPR]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204fc7 rfl sameMx)
    0x205000 0x204fc9 (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x204fc9) ?ip3 ?go3
  case ip3 =>
    simp only [StatusFlags.ofRFLAGS_store]
    try simp only [rootTestZ]
    try simp only [rootTestZ']
    try simp only [rootTestNZ]
    try simp only [rootTestNZ']
    first
      | (simp; done)
      | simp [setccSpec]
  case go3 =>
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fc9 rfl sameMx) with [Direct.Form.imm32X]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fcf rfl sameMx) with
    [hbp,word64_at,Direct.Form.subLoad64,Direct.Form.sub_value]
  · slot_guard [hbp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fd3 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fda rfl sameMx) with [rdx]
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204fdd rfl sameMx)
    0x205000 0x204fdf (by decide +kernel) rfl (by decide) rfl ?_
  refine AvoidCert.atPc (pc := 0x204fdf) ?ip4 ?go4
  case ip4 =>
    simp only [StatusFlags.ofRFLAGS_store]
    rw [rootNotAbove _ big]
    rfl
  case go4 =>
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fdf rfl sameMx) with [hbp,word64_at]
  · slot_guard [hbp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fe3 rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fea rfl sameMx) with []
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204fed rfl sameMx) with [hsp,SlotModel.Form.call]
  · slot_guard [hsp,View.sp,View.reg]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  all_goals try direct_normalize
  all_goals try trivial
  apply AvoidCert.done
  refine ⟨by simp,by simp,by simp [hbp],by simp,by simp,by simp,by simp [rsi],
    by simp [rdi],?_,?_⟩
  · intro t ht kt
    simp at kt
    obtain ⟨h0,h1,h2,h3,h4,h5,h13,h14⟩ := kt
    have := keep t ht (by simp; omega)
    simp [Ne.symm h0,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h13,
      Ne.symm h14,this]
  · simp [getcwdRootRam]

end Kernel.Proofs.Direct.SlotModel.ProcessRun
