import Kernel.Proofs.NicAdminGetcwdRoot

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

structure GetcwdSaves (rs : Direct.ProcessRun.Regs) (m : Ram) : Prop where
  bx : memLoad m 0x123fee8 64 = rs[3]
  r12 : memLoad m 0x123fef0 64 = rs[12]
  r13 : memLoad m 0x123fef8 64 = rs[13]
  r14 : memLoad m 0x123ff00 64 = rs[14]
  r15 : memLoad m 0x123ff08 64 = rs[15]
  bp : memLoad m 0x123ff10 64 = rs[5]
  ret : memLoad m 0x123ff18 64 = 0x200cae

structure GetcwdUnwind (rs : Direct.ProcessRun.Regs) (y : View) : Prop where
  pc : y.pc = 0x205000
  sp : y.regs[4] = 0x123feb0
  saves : GetcwdSaves rs y.ram

structure GetcwdReturned (rs : Direct.ProcessRun.Regs) (y z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  bx : z.regs[3] = rs[3]
  bp : z.regs[5] = rs[5]
  r12 : z.regs[12] = rs[12]
  r13 : z.regs[13] = rs[13]
  r14 : z.regs[14] = rs[14]
  r15 : z.regs[15] = rs[15]
  keep : KeepsRegs [3,4,5,12,13,14,15] y.regs z.regs
  ram : z.ram = y.ram

theorem getcwdUnwind {rs : Direct.ProcessRun.Regs} {y : View} (h : GetcwdUnwind rs y) :
    SysTransition.History.Safe.Proof 8 y (GetcwdReturned rs y) := by
  have sp := h.sp
  have w := h.saves
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip205000 rfl sameMx) with
    [sp,Direct.Form.add8]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip205004 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip205005 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip205007 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip205009 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip20500b rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip20500d rfl sameMx) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessRun.ip20500e rfl sameMx)
    0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · first | exact w.ret | simpa [sp] using w.ret
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals (try simp)
  all_goals (first | exact w.bx | exact w.r12 | exact w.r13 | exact w.r14 | exact w.r15 | exact w.bp | skip)
  intro t ht kt
  simp at kt
  obtain ⟨h3,h4,h5,h12,h13,h14,h15⟩ := kt
  simp [Ne.symm h3,Ne.symm h4,Ne.symm h5,Ne.symm h12,Ne.symm h13,Ne.symm h14,Ne.symm h15]

theorem rootAbove (v : Addr) (small : v.toNat < 2) :
    condHolds 7 (cmpSpec (2#64) v) = true := by
  have hv : v.toNat = 0 ∨ v.toNat = 1 := by omega
  rcases hv with hv | hv
  · have eq : v = 0 := BitVec.eq_of_toNat_eq (by simp [hv])
    subst eq
    rw [condHolds_7]
    rfl
  · have eq : v = 1 := BitVec.eq_of_toNat_eq (by simp [hv])
    subst eq
    rw [condHolds_7]
    rfl

def getcwdRootBadRam (rs : Direct.ProcessRun.Regs) (m : Ram) : Ram :=
  memStore (memStore (getcwdFrameRam rs m) 0x6293fe (0x2f : BitVec 8)) 0x123fed8 (0xfe : Addr)

theorem getcwdRootRam_eq (rs : Direct.ProcessRun.Regs) (m : Ram) :
    getcwdRootRam rs m = memStore (getcwdRootBadRam rs m) 0x123fea8 (0x204ff2 : Addr) := rfl

structure GetcwdRootBad (rs : Direct.ProcessRun.Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x205000
  sp : y.regs[4] = 0x123feb0
  bp : y.regs[5] = 0x123ff10
  value : y.regs[0] = 0xffffffffffffffea
  keep : KeepsRegs [0,1,3,4,5,13,14] rs y.regs
  mem : y.ram = getcwdRootBadRam rs m

theorem getcwdRootBad (rs : Direct.ProcessRun.Regs) (m : Ram) {y : View}
    (h : GetcwdFramed rs m 0 y) (small : rs[2].toNat < 2) :
    SysTransition.History.Safe.Proof 16 y (GetcwdRootBad rs m) := by
  obtain ⟨pc,regs,fl,ram⟩ := y
  obtain ⟨hpc,hsp,hbp,hcwd,hpos,keep,hmem⟩ := h
  dsimp only at hpc hsp hbp hcwd hpos keep hmem
  subst hpc hmem
  have rdx : regs[2] = rs[2] := keep 2 (by decide) (by decide)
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
  refine AvoidCert.atPc (pc := 0x205000) ?ip4 ?go4
  case ip4 =>
    simp only [StatusFlags.ofRFLAGS_store]
    rw [rootAbove _ small]
    rfl
  case go4 =>
  all_goals try direct_normalize
  all_goals try trivial
  apply AvoidCert.done
  refine ⟨by simp,by simp [hsp],by simp [hbp],?_,?_,?_⟩
  · first | rfl | (simp; done) | (simp; rfl)
  · intro t ht kt
    simp at kt
    obtain ⟨h0,h1,h3,h4,h5,h13,h14⟩ := kt
    have := keep t ht (by simp; omega)
    simp [Ne.symm h0,Ne.symm h3,Ne.symm h13,Ne.symm h14,this]
  · simp [getcwdRootBadRam]

theorem rootBadSaves (rs : Direct.ProcessRun.Regs) (m : Ram)
    (ret : memLoad m 0x123ff18 64 = 0x200cae) : GetcwdSaves rs (getcwdRootBadRam rs m) := by
  constructor <;>
    simp (disch := (unfold Separate; simp only [BitVec.reduceToNat]; omega)) only
      [getcwdRootBadRam,getcwdFrameRam,read_past,word64_at,ret]

theorem rootCallSaves (rs : Direct.ProcessRun.Regs) (m : Ram)
    (ret : memLoad m 0x123ff18 64 = 0x200cae) : GetcwdSaves rs (getcwdRootRam rs m) := by
  have w := rootBadSaves rs m ret
  rw [getcwdRootRam_eq]
  have r (b : Addr) (hb : Separate 0x123fea8 (64/8) b (64/8)) :
      memLoad (memStore (getcwdRootBadRam rs m) 0x123fea8 (0x204ff2 : Addr)) b 64 =
        memLoad (getcwdRootBadRam rs m) b 64 := read_past _ _ _ _ _ hb
  exact ⟨(r _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)).trans w.bx,
    (r _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)).trans w.r12,
    (r _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)).trans w.r13,
    (r _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)).trans w.r14,
    (r _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)).trans w.r15,
    (r _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)).trans w.bp,
    (r _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)).trans w.ret⟩

theorem getcwdRootEinval (rs : Direct.ProcessRun.Regs) (m : Ram) {y : View}
    (h : GetcwdFramed rs m 0 y) (small : rs[2].toNat < 2)
    (ret : memLoad m 0x123ff18 64 = 0x200cae) :
    SysTransition.History.Safe.Proof (16 + 8) y
      (fun z => ∃ u, GetcwdRootBad rs m u ∧ GetcwdReturned rs u z) := by
  refine (getcwdRootBad rs m h small).bind fun u hu => ?_
  have saves : GetcwdSaves rs u.ram := by
    rw [hu.mem]
    exact rootBadSaves rs m ret
  exact (getcwdUnwind ⟨hu.pc,hu.sp,saves⟩).weaken fun z hz => ⟨u,hu,hz⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
