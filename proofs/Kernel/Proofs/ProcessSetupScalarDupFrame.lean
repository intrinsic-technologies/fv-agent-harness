import Kernel.Proofs.ProcessSetupScalarWrite
import Kernel.Proofs.ProcessFilesDupValue

namespace Kernel.Proofs.Direct.ProcessSetup
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.KernelObjects.FdPipe.Linked (fileField fileField_toNat)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open SlotModel.FsRun.Dup2
open SlotModel.FsRun.Fcntl (slot_nat ref_nat file counted Valid counted_frame)
open SlotModel.FsRecovery.Close (Room tag)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {x y z : View} {i : Fin 16} {m : Ram} {d : Addr} {words : Nat} {o : Fin 128}

private def DupBytes (o : Fin 128) (p : Addr) : Prop :=
  FsRun.Metadata p ∨ Window (fileField o.val 4).toNat 4 p

private theorem install (small : d.toNat < 32) (m : Ram) (a : BitVec 16) (b : BitVec 8) :
    Frame (DupBytes o) m (SlotModel.FsRun.Fcntl.put m i d a b) := by
  have addr := slot_nat i small
  have off := fileField_toNat (i := o.val) (off := 4) (by omega)
  apply (put_outside small m a b).mono
  intro p hp win
  simp only [DupBytes,FsRun.Metadata,Window] at hp
  unfold Window at win
  omega

private theorem acquire (sp : x.regs[4] = 0x123ff18) (b : Body x y)
    (ok : Valid (file x.ram i x.regs[6])) :
    Frame (DupBytes o) x.ram (counted (frame (x.regs[4]-40) y) (file y.ram i y.regs[6])) := by
  have stack : SlotModel.FsRun.Fcntl.Stack x.regs[4] := by
    rw [sp]; unfold SlotModel.FsRun.Fcntl.Stack; decide
  obtain ⟨area,low⟩ := stackArea stack
  have valid : Valid (file y.ram i y.regs[6]) := by rw [file_body b]; exact ok
  have addr := ref_nat valid
  have hi := valid.2
  have off := fileField_toNat (i := o.val) (off := 4) (by omega)
  rw [← b.ram]
  refine ((frame_frame area y).mono ?_).trans ((counted_frame _ valid).mono ?_)
  · intro p hp win
    simp only [DupBytes,FsRun.Metadata,Window] at hp
    unfold Window at win
    omega
  intro p hp win
  simp only [DupBytes,FsRun.Metadata,Window] at hp
  unfold Window at win
  by_cases h : o.val = (file y.ram i y.regs[6]).toNat - 1 <;> omega

theorem dupMetadata {tables : FdTables x.ram} (sp : x.regs[4] = 0x123ff18)
    (pipes : NoRegular x.ram i) (post : Dup2Post x i 0x200cae words tables z) :
    Frame FsRun.Metadata x.ram z.ram := by
  rcases post with ⟨_,back⟩ | ⟨y,b,e,_,_,_,_,_,ram⟩ |
    ⟨y,occ,small,b,e,_,_,_,_,mid,put,ram⟩
  · rw [back.ram]
    exact .refl _
  · obtain ⟨_,small,ok⟩ := notEarly e
    rw [ram,emptyRam]
    exact ((acquire (o := 0) sp b ok).trans (install small _ _ _)).mono fun _ hp => .inl hp
  obtain ⟨_,_,ok⟩ := notEarly e
  have s48 : ((x.regs[4]-40)-8).toNat = 0x123fee8 := by rw [sp]; rfl
  have st : Room ((x.regs[4]-40)-8) 40 := by unfold Room; rw [s48]; decide
  let o := targetIndex x i occ (file_bound tables i small)
  have sel : slotNumber x.ram i ⟨x.regs[2].toNat,small⟩ = o.val + 1 := by
    have nz : (file x.ram i x.regs[2]).toNat ≠ 0 := fun eq => occ (BitVec.eq_of_toNat_eq eq)
    rw [FsRun.slot_read,slot_u16 _ i small]
    change _ = (file x.ram i x.regs[2]).toNat - 1 + 1
    omega
  have off := fileField_toNat (i := o.val) (off := 4) (by omega)
  have kept : Frame (DupBytes o) x.ram (callRam x y i) := by
    unfold callRam
    refine ((acquire (o := o) sp b ok).trans (install (i := i) small _ 0 0)).trans ?_
    refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    intro p hp lo hi
    simp only [DupBytes,FsRun.Metadata,Window] at hp
    omega
  have tagEq : tag (callRam x y i) o = ofKind x.ram o.val := by
    rw [← tagKind x.ram o]
    unfold tag
    exact kept.load ⟨by omega,by omega,fun _ lo hi => .inr ⟨lo,hi⟩⟩
  have kind : tag (callRam x y i) o = 3 ∨ tag (callRam x y i) o = 4 := by
    rw [tagEq]
    exact pipes _ o sel
  rw [ram]
  exact (kept.mono fun _ hp => .inl hp).trans ((putMetadata put st kind).trans
    ((install (o := 0) small _ _ _).mono fun _ hp => .inl hp))

end Kernel.Proofs.Direct.ProcessSetup
