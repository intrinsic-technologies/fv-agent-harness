import Kernel.Proofs.NicAdminMacWriteRing
import Kernel.Proofs.DwordCompareWriteFileCall

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
stack_read DwordCompare.Write.checkAppend
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRun (Metadata RuntimeTables)
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep park_kstack storeOK frame_away)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {i : Fin 16} {s ret a : Addr} {x y : View} {k : Fin 128} {m : Ram}

theorem ofile_away (k : Fin 128) (j : Nat) (hj : j < 8) :
    ¬ ParkKeep (ofileAddr k.val + 16 + BitVec.ofNat 64 j) := by
  have b := ofileAddr_bounds k.isLt
  have e : (ofileAddr k.val).toNat = 0x211d60 + 24 * k.val := by
    unfold ofileAddr
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := k.isLt; omega)]
  have e16 : (ofileAddr k.val + 16).toNat = (ofileAddr k.val).toNat + 16 :=
    addr_sum _ 16 (by omega)
  have ej : (ofileAddr k.val + 16 + BitVec.ofNat 64 j).toNat = (ofileAddr k.val + 16).toNat + j :=
    addr_sum _ j (by omega)
  exact SysTransition.ParkKeep.not_offset k.isLt hj (by omega)

theorem seekEndP (pc : x.pc = 0x202813) (ptr : x.regs[14] = ofileAddr k.val)
    (bound : (ofObj x.ram k.val).toNat < 256) :
    HighCert.ATrackTP w C ParkKeep D J 4 x
      (Positioned x k (setPosition x.ram k (sizeNow x.ram k))) := by
  apply HighCert.ATrackTP.atPc pc
  tame_stepP ip202813 with [Direct.RandomRun.load32X,ptr]
  · exact ((row k).sub 8 4 (by decide)).mono fun _ => Workspace.input
  tame_stepP ip202817 with [sizeAddress]
  tame_stepP ip20281e with [sizeAddress]
  · exact ((FsRecovery.Inode.inode bound).sub 8 8 (by decide)).mono fun _ => Workspace.input
  refine HighCert.ATrackTP.issue ip202825 rfl ?_ ?_
    (StackCopy.tame_auto ip202825 rfl StackCopy.mxField_rfl) (fun _ => ?_)
  · direct_regs [Form.store64,ptr]
    exact (row k).sub 16 8 (by decide)
  · intro sample
    direct_regs [Form.store64,ptr]
    exact storeOK (ofile_away k)
  try direct_regs [Form.store64,ptr]
  apply HighCert.ATrackTP.done
  refine ⟨rfl,?_,rfl,objectKept x.ram k _,memStore_isSome _ _ _,offsetFrame k _ _⟩
  intro j hj keep
  have ne : 0 ≠ j := fun e => keep (by simp [e])
  simp [ne]

theorem seekFixedP (pc : y.pc = 0x20280c) (ptr : y.regs[14] = ofileAddr k.val)
    (fr : Frame belowBuffer m y.ram) (bound : (ofObj m k.val).toNat < 256) :
    HighCert.ATrackTP w C ParkKeep D J (seekCost m k) y (Positioned y k (seekRam y.ram k)) := by
  have same : appendFlag y.ram k = appendFlag m k :=
    congrArg (fun v : BitVec 8 => v &&& 4) (rowFrame fr k 13 8 (by decide))
  have obj : ofObj y.ram k.val = ofObj m k.val := rowFrame fr k 8 32 (by decide)
  have test := HighCert.ATrackTP.ofStack (w := w) (C := C) (D := D) (J := J)
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.checkAppend (k := k) pc ptr)
    park_kstack
  unfold seekCost seekRam
  rw [same] at test ⊢
  by_cases zero : appendFlag m k = 0
  · rw [ite_eq_left zero] at test
    rw [ite_eq_left zero,ite_eq_left zero]
    refine test.weaken ?_
    intro z h
    exact ⟨h.pc,fun j hj _ => by rw [h.regs],h.ram,by rw [h.ram],
      by rw [h.ram]; exact fun _ => id,by rw [h.ram]; exact Frame.refl _⟩
  rw [ite_eq_right zero] at test
  rw [ite_eq_right zero,ite_eq_right zero]
  refine test.bind (k := 4) ?_
  intro z h
  refine (seekEndP (k := k) h.pc (by rw [h.regs,ptr]) (by rw [h.ram,obj]; exact bound)).weaken ?_
  intro u q
  refine ⟨q.pc,fun j hj f => by rw [q.keep j hj f,h.regs],?_,?_,?_,?_⟩
  · rw [q.ram,h.ram]
  · rw [q.obj,h.ram]
  · rw [← h.ram]; exact q.present
  · rw [← h.ram]; exact q.frame

theorem callWriteP (pc : x.pc = 0x202829) (ptr : x.regs[14] = ofileAddr k.val)
    (sp : x.regs[4] = a+8) (area : Area a 8) :
    HighCert.ATrackTP w C ParkKeep D J 5 x (AtWrite x k a) := by
  refine HighCert.ATrackTP.weaken (Q := (· = writeEntry x k a)) ?_
    (fun y h => h.symm ▸ writeArgs x k area)
  apply HighCert.ATrackTP.atPc pc
  tame_stepP ip202829 with [Direct.RandomRun.load32X,ptr]
  · exact ((row k).sub 8 4 (by decide)).mono fun _ => Workspace.input
  tame_stepP ip20282d with [ptr]
  · exact ((row k).sub 16 8 (by decide)).mono fun _ => Workspace.input
  tame_stepP ip202831 with []
  tame_stepP ip202836 with []
  refine SlotModel.tameCallP ip202839 0x203470 0x20283e (by decide) rfl (by decide) rfl ?_ ?_
    (.done ?_)
  · simpa [View.sp,View.reg,sp,BitVec.add_sub_cancel] using area.inside
  · simpa [View.sp,View.reg,sp,BitVec.add_sub_cancel] using frame_away area.lo area.hi
  simp [writeEntry,View.sp,View.reg,View.put,sp,BitVec.add_sub_cancel,ofObj,position,kbuf]

theorem Staged.callFileP (r : Staged x i s ret (ofileAddr k.val) false y)
    (h : Input i s ret x) (bound : (ofObj x.ram k.val).toNat < 256) :
    HighCert.ATrackTP w C ParkKeep D J (seekCost x.ram k + 5) y (FileEntry x i s ret k) := by
  refine (seekFixedP r.pc r.ptr (r.meta h.area) bound).bind ?_
  intro z q
  have ptr : z.regs[14] = ofileAddr k.val := (q.keep 14 (by decide) (by decide)).trans r.ptr
  have sp : z.regs[4] = s+72+8 := by
    rw [q.keep 4 (by decide) (by decide),r.held.sp,BitVec.add_assoc]; rfl
  exact (callWriteP (k := k) q.pc ptr sp h.area.word).weaken fun _ a => r.fileEntry h bound q a

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
