import Kernel.Proofs.ProcessOutChmodFrame
import Kernel.Proofs.UserCopyReplay

namespace Kernel.Proofs.Direct.ProcessOutside.Chmod
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoUid inoMode zext32_low)
open Direct.LoaderBoundary (AvoidCert)
open SlotModel.FsRun.FamilyFiles
open SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
set_option pp.structureInstances false

abbrev Code := AvoidCert Keep SlotModel.SysTransition.History.Site

copy_replay Kernel.Proofs.ChmodFrame [
  Kernel.Proofs.Direct.SlotModel.SysTransition.History.Protected =>
    Kernel.Proofs.Direct.ProcessOutside.Chmod.Keep
] in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.chmodCheck
     Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.ChmodExit.finish
     Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.chmodFailed
     Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.chmodInode
     Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.chmodMissing
     Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.chmodOwner

open Kernel.Proofs.ChmodFrame.Kernel.Proofs.Direct.SlotModel.FsRun

theorem enter (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (cap : memLoad m (fieldAddr i 708) 32 ≠ 0) :
    Code 14 ⟨0x204310,rs,fl,m⟩ (ChmodCall rs m) := by
  apply AvoidCert.bind (k := 12) (FamilyFiles.chmodCheck rs fl m i proc)
  rintro _ rfl
  simp only [tested,cap,↓reduceIte]
  slot_avoid_step (stamp _ _ ip204319 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact stack (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip20431a rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip20431d rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact stack (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip20431f rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact stack (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip204320 rfl sameMx) with
    [sp,Direct.Form.subImm8,Direct.Form.sub_value]
  slot_avoid_step (stamp _ _ ip204324 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip204327 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip20432a rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip20432e rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip204332 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip204337 rfl sameMx) with
    [sp,Direct.Form.imm32X,Direct.Form.assign]
  refine AvoidCert.call (stamp _ _ ip20433d rfl sameMx) 0x203f10 0x204342
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact stack_ws _ (by decide) (by decide)
  · exact stack (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | exact Frame.refl _ | rfl | simp

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {y : View} {n : Nat} {i : Fin 16}
    {w : InitialWorld}

theorem store (lo : 3 ≤ n) (h : ChmodOwner rs m i n y) (hn : n < 256)
    (own : inoUid m n = memLoad m (fieldAddr i 700) 32) :
    Code 7 y (ChmodExit rs (chmodUpdate m n rs[2]) 0) := by
  have pc := h.pc
  rw [ite_eq_left own] at pc
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204381 rfl sameMx) with []
  slot_avoid_step (stamp _ _ ip204386 rfl sameMx) with
    [Direct.EntryRestore.Nic.Wait.mask,h.cx,SlotModel.FsRun.Open.Mode.modeEa,Direct.UserMap.and_value]
  · exact ((SlotModel.FsRecovery.Inode.inode hn).sub 16 4 (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (stamp _ _ ip20438c rfl sameMx) with
    [Direct.IngressFilter.andImm32X,Direct.UserMap.and_value,h.mode]
  slot_avoid_step (stamp _ _ ip204393 rfl sameMx) with [Direct.PrepPci.or32X,zext32_low]
  slot_avoid_step (stamp _ _ ip204396 rfl sameMx) with
    [SlotModel.Form.store32X,h.cx,SlotModel.FsRun.Open.Mode.modeEa,zext32_low]
  · exact (SlotModel.FsRecovery.Inode.inode hn).sub 16 4 (by decide)
  · exact mode lo hn _
  slot_avoid_step (stamp _ _ ip20439d rfl sameMx) with []
  refine AvoidCert.jump (stamp _ _ ip20439f rfl sameMx) 0x204347 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,by simpa using h.sp,by simpa using h.stride,by simp,?_⟩
  simp only [h.ram,chmodUpdate]
  exact congrArg (memStore m (inodeAddr n + 16)) (chmodBits (rs[2].setWidth 32) (inoMode m n))

theorem finish (boot : Direct.FsRun.BootState w y.ram)
    (uid : memLoad y.ram (fieldAddr i 700) 32 ≠ 0)
    (h : ChmodResolved rs m y) (proc : rs[7] = entryAddr i) :
    ∃ k, Code k y (ChmodDone rs y.ram i) := by
  by_cases ok : y.regs[0] = 0
  · have load := FamilyFiles.chmodInode h ok
    rcases h.success ok with small | miss
    · let n := (memLoad y.ram 0x123fefc 32).toNat
      have hn : n < 256 := small
      have owner : Code 11 y (ChmodOwner rs y.ram i n) := by
        apply AvoidCert.bind (k := 5) load
        intro z got
        apply FamilyFiles.chmodOwner _ proc hn
        unfold n
        rw [BitVec.ofNat_toNat]
        exact got
      by_cases own : inoUid y.ram n = memLoad y.ram (fieldAddr i 700) 32
      · refine ⟨23,owner.bind (k := 12) ?_⟩
        intro z check
        apply AvoidCert.bind (k := 5) (store (chmodMutable boot uid own) check hn own)
        intro u ep
        have saved := (chmodSaved hn rs[2] y.ram 0x123ff00 (by decide) (by decide)).trans h.saved
        have ret := (chmodSaved hn rs[2] y.ram 0x123ff18 (by decide) (by decide)).trans h.ret
        exact (FamilyFiles.ChmodExit.finish ep saved ret).weaken fun _ out =>
          ⟨0,by decide,_,out,.inr ⟨n,hn,own,rfl⟩⟩
      · refine ⟨16,owner.bind (k := 5) ?_⟩
        intro z check
        have pc := check.pc
        rw [ite_eq_right own] at pc
        have ep : ChmodExit rs y.ram 0xffffffffffffffff z :=
          ⟨pc,check.sp,check.stride,check.ax,check.ram⟩
        exact (FamilyFiles.ChmodExit.finish ep h.saved h.ret).weaken fun _ out =>
          ⟨_,by decide,_,out,.inl rfl⟩
    · rw [miss] at load
      refine ⟨13,load.bind (k := 7) ?_⟩
      intro z got
      apply AvoidCert.bind (k := 5) (FamilyFiles.chmodMissing got)
      intro u ep
      exact (FamilyFiles.ChmodExit.finish ep h.saved h.ret).weaken fun _ out =>
        ⟨_,by decide,_,out,.inl rfl⟩
  · exact ⟨7,(FamilyFiles.chmodFailed h ok).weaken fun _ out => ⟨_,h.nonblocking,_,out,.inl rfl⟩⟩

end Kernel.Proofs.Direct.ProcessOutside.Chmod
