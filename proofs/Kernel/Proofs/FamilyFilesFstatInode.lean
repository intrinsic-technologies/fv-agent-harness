import Kernel.Proofs.FamilyFilesFstatKind

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure FstatWords (rs : Direct.ProcessRun.Regs) (m : Ram) (x : View) : Prop where
  sp : x.regs[4] = 0x123fec0
  bx : x.regs[3] = rs[2]
  proc : x.regs[15] = rs[7]
  dst : x.regs[7] = 0x123fed8
  bp : memLoad x.ram 0x123fec0 64 = 0x123ff10
  ret : memLoad x.ram 0x123fec8 64 = 0x202c7a
  frame : Frame copy32Keep (fstatStack rs m) x.ram

structure FstatMode (rs : Direct.ProcessRun.Regs) (m : Ram) (idx : Nat) (x : View) : Prop
    extends FstatWords rs m x where
  pc : x.pc = 0x2037df ∨ x.pc = 0x2037e3
  ax : x.regs[0] = BitVec.ofNat 64 (8296*idx)

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {idx : Nat} {x y : View}

theorem FstatInode.fields (h : FstatInode rs m idx x) (hn : idx < 256) :
    Framed.Proof 14 x (FstatMode rs m idx) := by
  have sp := h.sp
  have dst := h.dst
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ ip2037a0 rfl sameMx rfl) with [sp,h.bp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2037a1 rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip2037a4 rfl sameMx rfl) with [Direct.Form.move32,h.index]
  slot_avoid_step (stamp _ _ ip2037a6 rfl sameMx rfl) with
    [Direct.Form.mulImm32,Direct.Form.mul_value,Open.Mode.scale hn]
  slot_avoid_step (stamp _ _ ip2037ad rfl sameMx rfl) with [dst]
  · slot_guard [dst]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2037b4 rfl sameMx rfl) with [Direct.FsRecovery.Inode.id_ea]
  · exact (FsRecovery.Inode.first hn).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ ip2037bb rfl sameMx rfl) with [dst]
  · slot_guard [dst]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2037bf rfl sameMx rfl) with [Open.Mode.modeEa]
  · exact ((FsRecovery.Inode.inode hn).sub 16 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ ip2037c5 rfl sameMx rfl) with [dst]
  · slot_guard [dst]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2037c8 rfl sameMx rfl) with [Resolve.uidEa]
  · exact ((FsRecovery.Inode.inode hn).sub 20 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ ip2037ce rfl sameMx rfl) with [dst]
  · slot_guard [dst]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2037d1 rfl sameMx rfl) with
    [Direct.PrepMemory.andImm32,Direct.UserAlloc.and_value]
  slot_avoid_step (stamp _ _ ip2037d7 rfl sameMx rfl) with [Direct.PrepMap.cmpImm32]
  refine AvoidCert.jcc (stamp _ _ ip2037dd rfl sameMx rfl) 0x2037e3 0x2037df
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨by simp,by simpa using h.bx,by simpa using h.proc,by simpa using h.dst,
    ?_,?_,?_⟩,?_,by simp⟩
  · rw [read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide),
      read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide)]
    exact word64_at x.ram 0x123fec0 0x123ff10
  · rw [read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide),
      read_past _ _ _ _ _ (by decide),read_past _ _ _ _ _ (by decide),
      read_past _ _ _ _ _ (by decide),h.ret]
  · exact fstatStore _ (fstatStore _ (fstatStore _ (fstatStore _ (fstatStore _ h.frame
      (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
      (by decide) (by decide)) (by decide) (by decide)
  · split
    · exact .inr rfl
    · exact .inl rfl

theorem FstatMode.transfer (h : FstatMode rs m idx x) (mt : Matches x y) :
    FstatMode rs m idx y := by
  refine ⟨⟨by rw [mt.regs,h.sp],by rw [mt.regs,h.bx],by rw [mt.regs,h.proc],
    by rw [mt.regs,h.dst],?_,?_,h.frame.trans (mt.mem.mono fun _ hp => hp.1)⟩,
    by rw [mt.pc]; exact h.pc,by rw [mt.regs,h.ax]⟩
  · exact (mt.mem.load (n := 64) ((stack_ws _ (by decide) (by decide)).mono
      fun _ => Workspace.input)).trans h.bp
  · exact (mt.mem.load (n := 64) ((stack_ws _ (by decide) (by decide)).mono
      fun _ => Workspace.input)).trans h.ret

def FstatSized (rs : Direct.ProcessRun.Regs) (m : Ram) (x : View) :=
  x.pc = 0x2037ea ∧ FstatWords rs m x

theorem FstatMode.size (h : FstatMode rs m idx x) (hn : idx < 256) :
    ∃ cost, Framed.Proof cost x (FstatSized rs m) := by
  rcases h.pc with dir | regular
  · refine ⟨2,AvoidCert.atPc dir ?_⟩
    slot_avoid_step (stamp _ _ ip2037df rfl sameMx rfl) with []
    refine AvoidCert.jump (stamp _ _ ip2037e1 rfl sameMx rfl) 0x2037ea
      (by decide +kernel) (by decide) rfl ?_
    apply AvoidCert.done
    exact ⟨rfl,by simpa using h.sp,by simpa using h.bx,by simpa using h.proc,
      by simpa using h.dst,h.bp,h.ret,h.frame⟩
  · refine ⟨1,AvoidCert.atPc regular ?_⟩
    slot_avoid_step (stamp _ _ ip2037e3 rfl sameMx rfl) with [h.ax,Direct.FsRecovery.Inode.size_ea]
    · exact ((FsRecovery.Inode.inode hn).sub 8 8 (by decide)).mono fun _ => Workspace.input
    apply AvoidCert.done
    exact ⟨rfl,by simpa using h.sp,by simpa using h.bx,by simpa using h.proc,
      by simpa using h.dst,h.bp,h.ret,h.frame⟩

theorem FstatSized.finish (a : FstatSized rs m x) : Framed.Proof 5 x (FstatBuilt rs m) := by
  have h := a.2
  have sp := h.sp
  have dst := h.dst
  apply AvoidCert.atPc a.1
  slot_avoid_step (stamp _ _ ip2037ea rfl sameMx rfl) with [dst]
  · slot_guard [dst]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2037ee rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ ip2037ef rfl sameMx rfl) 0x202c7a (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · exact (read_past _ _ _ _ _ (by decide)).trans h.ret
  slot_avoid_step (stamp _ _ ip202c7a rfl sameMx rfl) with []
  refine AvoidCert.jump (stamp _ _ ip202c7d rfl sameMx rfl) 0x202c9b
    (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨rfl,by simp,?_,by simpa using h.bx,by simpa using h.proc,
    by simpa using h.proc⟩,fstatStore _ h.frame (by decide) (by decide)⟩
  simpa using h.bp

theorem FstatMode.built (h : FstatMode rs m idx x) (hn : idx < 256) :
    ∃ cost, Framed.Proof cost x (FstatBuilt rs m) := by
  obtain ⟨len,path⟩ := h.size hn
  exact ⟨len+5,path.bind (k := 5) fun _ out => out.finish⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
