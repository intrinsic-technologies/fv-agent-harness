import Kernel.Proofs.FamilyFilesChmodTail

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inoUid inoMode inodeAddr_bounds fieldAddr_toNat zext32_low)
open Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def chmodUpdate (m : Ram) (n : Nat) (arg : Addr) : Ram :=
  memStore m (inodeAddr n + 16) ((inoMode m n &&& 0xf000) ||| (arg.setWidth 32 &&& 0x1ff))

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {y z : View} {n : Nat} {i : Fin 16}

theorem chmodPosition (hn : n < 256) :
    0x222ae0 ≤ (inodeAddr n + 16#64).toNat ∧ (inodeAddr n + 16#64).toNat + 4 ≤ 0x4292e0 := by
  have ea : (inodeAddr n + 16#64).toNat = (inodeAddr n).toNat + 16 :=
    fieldAddr_toNat hn (c := 16) (by decide)
  have bound := inodeAddr_bounds hn
  omega

theorem chmodProtected (hn : n < 256) (v : BitVec 32) :
    Avoids SysTransition.History.Protected (Write.store (inodeAddr n + 16#64) v).journal := by
  have pos := chmodPosition hn
  apply SysTransition.History.LoaderBoundary.protectedConst
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · exact decide_eq_true (by omega)

theorem chmodBits (v mode : BitVec 32) :
    (v &&& 0x1ff) ||| (0xf000 &&& mode) = (mode &&& 0xf000) ||| (v &&& 0x1ff) := by
  rw [BitVec.or_comm,BitVec.and_comm 0xf000]

theorem chmodStore (h : ChmodOwner rs m i n y) (hn : n < 256)
    (own : inoUid m n = memLoad m (fieldAddr i 700) 32) :
    Proof 7 y (ChmodExit rs (chmodUpdate m n rs[2]) 0) := by
  have pc := h.pc
  rw [ite_eq_left own] at pc
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204381 rfl sameMx) with []
  slot_avoid_step (stamp _ _ ip204386 rfl sameMx) with
    [Direct.EntryRestore.Nic.Wait.mask,h.cx,Open.Mode.modeEa,Direct.UserMap.and_value]
  · exact ((FsRecovery.Inode.inode hn).sub 16 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ ip20438c rfl sameMx) with
    [Direct.IngressFilter.andImm32X,Direct.UserMap.and_value,h.mode]
  slot_avoid_step (stamp _ _ ip204393 rfl sameMx) with [Direct.PrepPci.or32X,zext32_low]
  slot_avoid_step (stamp _ _ ip204396 rfl sameMx) with [Form.store32X,h.cx,Open.Mode.modeEa,zext32_low]
  · exact (FsRecovery.Inode.inode hn).sub 16 4 (by decide)
  · exact chmodProtected hn _
  slot_avoid_step (stamp _ _ ip20439d rfl sameMx) with []
  refine AvoidCert.jump (stamp _ _ ip20439f rfl sameMx) 0x204347 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,by simpa using h.sp,by simpa using h.stride,by simp,?_⟩
  simp only [h.ram,chmodUpdate]
  exact congrArg (memStore m (inodeAddr n + 16)) (chmodBits (rs[2].setWidth 32) (inoMode m n))

theorem chmodSaved (hn : n < 256) (arg : Addr) (m : Ram) (a : Addr)
    (lo : 0x123ff00 ≤ a.toNat) (hi : a.toNat ≤ 0x123ff18) :
    memLoad (chmodUpdate m n arg) a 64 = memLoad m a 64 := by
  have pos := chmodPosition hn
  refine read_past _ _ _ _ _ ?_
  change Separate (inodeAddr n + 16#64) 4 a 8
  unfold Separate
  omega

def ChmodDone (rs : Direct.ProcessRun.Regs) (m : Ram) (i : Fin 16) (z : View) : Prop :=
  ∃ r, r ≠ KernelObjects.Dispatch.kBlock ∧ ∃ t, ChmodReturn rs t r z ∧
    (t = m ∨ ∃ n, n < 256 ∧ inoUid m n = memLoad m (fieldAddr i 700) 32 ∧
      t = chmodUpdate m n rs[2])

theorem ChmodResolved.finish (h : ChmodResolved rs m y) (proc : rs[7] = entryAddr i) :
    ∃ k, Proof k y (ChmodDone rs y.ram i) := by
  by_cases ok : y.regs[0] = 0
  · have load := chmodInode h ok
    rcases h.success ok with small | miss
    · let n := (memLoad y.ram 0x123fefc 32).toNat
      have hn : n < 256 := small
      have owner : Proof 11 y (ChmodOwner rs y.ram i n) := by
        apply AvoidCert.bind (k := 5) load
        intro z got
        apply chmodOwner _ proc hn
        unfold n
        rw [BitVec.ofNat_toNat]
        exact got
      by_cases own : inoUid y.ram n = memLoad y.ram (fieldAddr i 700) 32
      · refine ⟨23,owner.bind (k := 12) ?_⟩
        intro z check
        apply AvoidCert.bind (k := 5) (chmodStore check hn own)
        intro u ep
        have saved := (chmodSaved hn rs[2] y.ram 0x123ff00 (by decide) (by decide)).trans h.saved
        have ret := (chmodSaved hn rs[2] y.ram 0x123ff18 (by decide) (by decide)).trans h.ret
        exact (ep.finish saved ret).weaken fun _ out =>
          ⟨0,by decide,_,out,.inr ⟨n,hn,own,rfl⟩⟩
      · refine ⟨16,owner.bind (k := 5) ?_⟩
        intro z check
        have pc := check.pc
        rw [ite_eq_right own] at pc
        have ep : ChmodExit rs y.ram 0xffffffffffffffff z :=
          ⟨pc,check.sp,check.stride,check.ax,check.ram⟩
        exact (ep.finish h.saved h.ret).weaken fun _ out =>
          ⟨_,by decide,_,out,.inl rfl⟩
    · rw [miss] at load
      refine ⟨13,load.bind (k := 7) ?_⟩
      intro z got
      apply AvoidCert.bind (k := 5) (chmodMissing got)
      intro u ep
      exact (ep.finish h.saved h.ret).weaken fun _ out =>
        ⟨_,by decide,_,out,.inl rfl⟩
  · exact ⟨7,(chmodFailed h ok).weaken fun _ out => ⟨_,h.nonblocking,_,out,.inl rfl⟩⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
