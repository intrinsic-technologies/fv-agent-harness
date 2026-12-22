import Kernel.Proofs.FamilyFilesStatLookup
import Kernel.Proofs.FsRecoveryInodeEntry

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def statKeep (p : Addr) := Inputs p ∧ ¬ Window 0x123fec8 48 p

theorem statStore {m t : Ram} {a : Addr} {k : Nat} (v : BitVec k)
    (fr : Frame statKeep m t) (lo : 0x123fec8 ≤ a.toNat) (hi : a.toNat + k/8 ≤ 0x123fef8) :
    Frame statKeep m (memStore t a v) :=
  Frame.afterWrite _ _ _ fr (by omega) fun _ hp l u => hp.2 ⟨by omega,by omega⟩

structure StatParts (rs : Direct.ProcessRun.Regs) (m : Ram) (y : View) : Prop where
  bx : y.regs[3] = rs[2]
  bp : y.regs[5] = 0x123ff10
  sp : y.regs[4] = 0x123fed0
  caller : y.regs[14] = rs[7]
  stride : y.regs[15] = rs[15]
  frame : Frame statKeep m y.ram

structure StatKind (rs : Direct.ProcessRun.Regs) (m : Ram) (n : Nat) (y : View) : Prop
    extends StatParts rs m y where
  pc : y.pc = 0x2042ce ∨ y.pc = 0x2042e3
  ax : y.regs[0] = BitVec.ofNat 64 (8296*n)

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {y : View} {n : Nat}

theorem statFill (h : StatInode rs m (BitVec.ofNat 32 n) y) (hn : n < 256) :
    Framed.Proof 11 y (StatKind rs m n) := by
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
  refine ⟨⟨by simpa using h.bx,by simpa using h.bp,by simpa using h.sp,by simpa using h.caller,
    by simpa using h.stride,?_⟩,?_,by simp⟩
  · rw [h.ram]
    exact statStore _ (statStore _ (statStore _ (statStore _ (.refl _)
      (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
  · split
    · exact .inr rfl
    · exact .inl rfl

structure StatSized (rs : Direct.ProcessRun.Regs) (m : Ram) (y : View) : Prop
    extends StatParts rs m y where
  pc : y.pc = 0x2042ea

theorem statSize (h : StatKind rs m n y) (hn : n < 256) :
    ∃ cost, Framed.Proof cost y (StatSized rs m) := by
  rcases h.pc with dir | regular
  · refine ⟨2,AvoidCert.atPc dir ?_⟩
    slot_avoid_step (stamp _ _ ip2042ce rfl sameMx rfl) with []
    refine AvoidCert.jump (stamp _ _ ip2042d0 rfl sameMx rfl) 0x2042ea
      (by decide +kernel) (by decide) rfl ?_
    apply AvoidCert.done
    exact ⟨⟨by simpa using h.bx,by simpa using h.bp,by simpa using h.sp,by simpa using h.caller,
      by simpa using h.stride,h.frame⟩,rfl⟩
  · refine ⟨1,AvoidCert.atPc regular ?_⟩
    slot_avoid_step (stamp _ _ ip2042e3 rfl sameMx rfl) with [h.ax,Direct.FsRecovery.Inode.size_ea]
    · exact ((FsRecovery.Inode.inode hn).sub 8 8 (by decide)).mono fun _ => Workspace.input
    apply AvoidCert.done
    exact ⟨⟨by simpa using h.bx,by simpa using h.bp,by simpa using h.sp,by simpa using h.caller,
      by simpa using h.stride,h.frame⟩,rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
