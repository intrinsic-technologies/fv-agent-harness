import Kernel.Proofs.ProcessFileStatRecord

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcessFiles.StatRecord
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {y : View} {n : Nat}

theorem loadId (hn : n < 256) (m : Ram) (v : Addr) :
    memLoad (memStore m 0x123fed8#64 v) (inodeAddr n) 64 = inoId m n := by
  have := inodeAddr_bounds hn
  refine read_past _ _ _ _ _ ?_
  unfold Separate
  simp only [BitVec.reduceToNat]
  omega

theorem loadMode (hn : n < 256) (m : Ram) (v w : Addr) :
    memLoad (memStore (memStore m 0x123fed8#64 v) 0x123fee0#64 w)
      (inodeAddr n + 16#64) 32 = inoMode m n := by
  have := inodeAddr_bounds hn
  have off : (inodeAddr n + 16#64).toNat = (inodeAddr n).toNat + 16 :=
    fieldAddr_toNat hn (c := 16) (by decide)
  unfold inoMode
  rw [read_past,read_past]
  · rfl
  all_goals unfold Separate; simp only [off,BitVec.reduceToNat]; omega

theorem loadUid (hn : n < 256) (m : Ram) (v w : Addr) (q : BitVec 32) :
    memLoad (memStore (memStore (memStore m 0x123fed8#64 v) 0x123fee0#64 w) 0x123fee8#64 q)
      (inodeAddr n + 20#64) 32 = inoUid m n := by
  have := inodeAddr_bounds hn
  have off : (inodeAddr n + 20#64).toNat = (inodeAddr n).toNat + 20 :=
    fieldAddr_toNat hn (c := 20) (by decide)
  unfold inoUid
  rw [read_past,read_past,read_past]
  · rfl
  all_goals unfold Separate; simp only [off,BitVec.reduceToNat]; omega

structure Filled (rs : Direct.ProcessRun.Regs) (m : Ram) (n : Nat) (z : View) : Prop where
  kind : StatKind rs m n z
  bytes : OnStack z.ram (header m n)
  dir : z.pc = 0x2042ce → Resolve.curIsDir m n

theorem fillRecord (h : StatInode rs m (BitVec.ofNat 32 n) y) (hn : n < 256) :
    Framed.Proof 11 y (Filled rs m n) := by
  have ne : BitVec.ofNat 32 n ≠ 0xffffffff := by
    intro eq
    have := congrArg BitVec.toNat eq
    simp at this
    omega
  have pc := h.pc
  rw [ite_eq_right ne] at pc
  have bp := h.bp
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip204294 rfl sameMx rfl) with
    [h.ax,Direct.Form.mulImm32,Direct.Form.mul_value,Open.Mode.scale hn]
  slot_avoid_step (stamp _ _ ip20429b rfl sameMx rfl) with [bp]
  · slot_guard [bp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2042a3 rfl sameMx rfl) with [Direct.FsRecovery.Inode.id_ea]
  · exact (FsRecovery.Inode.first hn).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ ip2042aa rfl sameMx rfl) with [bp]
  · slot_guard [bp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2042ae rfl sameMx rfl) with [Open.Mode.modeEa]
  · exact ((FsRecovery.Inode.inode hn).sub 16 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ ip2042b4 rfl sameMx rfl) with [bp]
  · slot_guard [bp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2042b7 rfl sameMx rfl) with [Resolve.uidEa]
  · exact ((FsRecovery.Inode.inode hn).sub 20 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ ip2042bd rfl sameMx rfl) with [bp]
  · slot_guard [bp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2042c0 rfl sameMx rfl) with
    [Direct.PrepMemory.andImm32,Direct.UserAlloc.and_value]
  slot_avoid_step (stamp _ _ ip2042c6 rfl sameMx rfl) with [Direct.PrepMap.cmpImm32]
  refine AvoidCert.jcc (stamp _ _ ip2042cc rfl sameMx rfl) 0x2042e3 0x2042ce
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨⟨by simpa using h.bx,by simpa using h.bp,by simpa using h.sp,by simpa using h.caller,
    by simpa using h.stride,?_⟩,?_,by simp⟩,?_,?_⟩
  · rw [h.ram]
    exact statStore _ (statStore _ (statStore _ (statStore _ (.refl _)
      (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
  · split
    · exact .inr rfl
    · exact .inl rfl
  · rw [h.ram,loadId hn,loadMode hn,loadUid hn]
    exact storeHeader m n
  · simp only [StatusFlags.ofRFLAGS_store,neq_branch,h.ram,loadId hn,loadMode hn]
    by_cases d : (inoMode m n &&& 0xf000#32) = 0x4000#32
    · exact fun _ => d
    · simp [d]

theorem Filled.transfer {z : View} (a : Filled rs m n y) (mt : Matches y z) :
    Filled rs m n z :=
  ⟨a.kind.transfer mt,a.bytes.frame (by rw [header_length]; decide) mt.mem,
    fun hit => a.dir (mt.pc.symm.trans hit)⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData
