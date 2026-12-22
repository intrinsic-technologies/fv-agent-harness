import Kernel.Proofs.NicAdminGetcwdSites
import Kernel.Proofs.NicAdminGetcwdNoEnt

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

variable {i : Fin 16}

def getcwdFrameRam (rs : Direct.ProcessRun.Regs) (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore m
    0x123ff10 rs[5]) 0x123ff08 rs[15]) 0x123ff00 rs[14]) 0x123fef8 rs[13])
    0x123fef0 rs[12]) 0x123fee8 rs[3]) 0x6293ff (0 : BitVec 8)

structure GetcwdFramed (rs : Direct.ProcessRun.Regs) (m : Ram) (c : BitVec 32) (y : View) : Prop where
  pc : y.pc = 0x204ec5
  sp : y.regs[4] = 0x123feb0
  bp : y.regs[5] = 0x123ff10
  cwd : y.regs[1] = c.setWidth 64
  pos : y.regs[14] = 0xff
  keep : KeepsRegs [0,1,4,5,14] rs y.regs
  mem : y.ram = getcwdFrameRam rs m

theorem storeRip8 {P : Addr → Prop} {S : Addr → Form → Prop} {n : Nat} {Q : View → Prop}
    {x : View} {pc : Addr} {d : BitVec 32} {v : BitVec 8}
    (site : S pc (Form.legacyStoreImm8 (.rip d) v)) (a next : Addr)
    (hd : pc+7+d.signExtend 64 = a) (hf : pc+7 = next) (ip : x.pc = pc)
    (safe : Inside SlotModel.Workspace a 1)
    (avoid : Direct.LoaderBoundary.Avoids P (Write.store a v).journal)
    (cont : AvoidCert P S n ⟨next,x.regs,x.flags,memStore x.ram a v⟩ Q) :
    AvoidCert P S (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => ?_) fun _ => ?_
  · change Inside SlotModel.Workspace (x.pc+7+d.signExtend 64) 1
    rw [ip,hd]
    exact safe
  · change Direct.LoaderBoundary.Avoids P (Write.store (x.pc+7+d.signExtend 64) (v.signExtend 8)).journal
    rw [ip,hd,BitVec.signExtend_eq]
    exact avoid
  · change AvoidCert P S n ⟨x.pc+7,x.regs,x.flags,
      memStore x.ram (x.pc+7+d.signExtend 64) (v.signExtend 8)⟩ Q
    rw [ip,hd,hf,BitVec.signExtend_eq]
    exact cont

theorem getcwdFrame (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram)
    (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (cap : memLoad m (fieldAddr i 708) 32 ≠ 0)
    (small : (memLoad m (fieldAddr i 724) 32).toNat < 256)
    (live : memLoad m (KernelObjects.Ramfs.inodeAddr (memLoad m (fieldAddr i 724) 32).toNat + 28#64) 32 ≠ 0) :
    SysTransition.History.Safe.Proof 16 ⟨0x204e80,rs,fl,m⟩
      (GetcwdFramed rs m (memLoad m (fieldAddr i 724) 32)) := by
  refine AvoidCert.issue (stamp _ _ SlotModel.ProcessRun.ip204e80 rfl sameMx) rfl ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (rs[7] + 708) 4
    rw [proc]
    exact proc_input i (off := 708) (n := 4) (by decide)
  · change SysTransition.History.Safe.Proof 15
      ⟨0x204e87,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
    refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ip204e87 rfl sameMx)
      0x204f96 0x204e8d (by decide +kernel) rfl (by decide) rfl ?_
    refine AvoidCert.atPc (pc := 0x204e8d) ?ip ?go
    case ip =>
      show (if condHolds 4 (StatusFlags.ofRFLAGS
          ((cmpSpec (memLoad m (fieldAddr i 708) 32) 0).store fl))
        then (0x204f96 : Addr) else 0x204e8d) = 0x204e8d
      rw [flags_open fl _ cap]
      rfl
    case go =>
      try dsimp only
      slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e8d rfl sameMx) with [proc]
      · exact proc_input i (off := 724) (n := 4) (by decide)
      slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e93 rfl sameMx) with
        [proc,Direct.Form.mulImm32,Direct.Form.mul_value]
      have fa : entryAddr i + 724#64 = fieldAddr i 724 := rfl
      slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204e9a rfl sameMx) with
        [Direct.ProcessRun.cmpDword,fa,cwd_base,FsRecovery.Inode.links_ea]
      · exact ((FsRecovery.Inode.inode small).sub 28 4 (by decide)).mono fun _ => Workspace.input
      refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ip204ea1 rfl sameMx)
        0x204f9e 0x204ea7 (by decide +kernel) rfl (by decide) rfl ?_
      refine AvoidCert.atPc (pc := 0x204ea7) ?ip2 ?go2
      case ip2 =>
        dsimp only
        simp [StatusFlags.ofRFLAGS_store]
        exact (cap_zero _).trans (by simpa using live)
      case go2 =>
        try dsimp only
        slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204ea7 rfl sameMx) with [sp]
        · slot_guard [sp]
        · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
        slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204ea8 rfl sameMx) with [sp]
        slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204eab rfl sameMx) with [sp]
        · slot_guard [sp]
        · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
        slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204ead rfl sameMx) with [sp]
        · slot_guard [sp]
        · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
        slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204eaf rfl sameMx) with [sp]
        · slot_guard [sp]
        · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
        slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204eb1 rfl sameMx) with [sp]
        · slot_guard [sp]
        · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
        slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204eb3 rfl sameMx) with [sp]
        · slot_guard [sp]
        · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
        slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204eb4 rfl sameMx) with
          [sp,Direct.Form.subImm8,Direct.Form.sub_value]
        refine storeRip8 (stamp _ _ SlotModel.ProcessRun.ip204eb8 rfl sameMx) 0x6293ff 0x204ebf
          (by decide +kernel) (by decide) rfl
          ⟨by decide,by decide,fun p lo hi => by
            unfold SlotModel.Workspace
            left
            simp only [BitVec.reduceToNat] at lo hi
            omega⟩
          (SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)) ?_
        slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204ebf rfl sameMx) with [sp,Direct.Form.imm32X]
        all_goals try direct_normalize
        all_goals try trivial
        apply AvoidCert.done
        refine ⟨by simp,by simp,by simp,by simp,by simp,?_,?_⟩
        · intro t ht keep
          simp at keep
          obtain ⟨h0,h1,h4,h5,h14⟩ := keep
          simp [Ne.symm h0,Ne.symm h1,Ne.symm h4,Ne.symm h5,Ne.symm h14]
        · simp [getcwdFrameRam]

end Kernel.Proofs.Direct.SlotModel.ProcessRun
