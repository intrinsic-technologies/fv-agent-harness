import Kernel.Proofs.FamilyFilesDentsSites
import Kernel.Proofs.FamilyFilesDentsEntry

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def dentsKeep (p : Addr) := Inputs p ∧ ¬ Scratch p ∧ ¬ Window 0x629980 4096 p

structure DentsBase (rs : Direct.ProcessRun.Regs) (m : Ram) (n : BitVec 16) (r : Ram) : Prop where
  saved : DentsSaved rs n r
  proc : memLoad r 0x123fed8 64 = rs[7]
  limit : (memLoad r 0x123fec8 64).toNat ≤ 56
  frame : Frame dentsKeep m r

structure DentsLoop (rs : Direct.ProcessRun.Regs) (m : Ram) (n : BitVec 16) (j : Nat)
    (x : View) : Prop where
  pc : x.pc = 0x204461
  sp : x.regs[4] = 0x123fec0
  bp : x.regs[5] = 0x123ff10
  count : x.regs[7] = BitVec.ofNat 64 j
  bounded : j ≤ 56
  base : DentsBase rs m n x.ram

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {n : BitVec 16} {x : View}

theorem dentsLimit (v : Addr) :
    (mulResult (cmovSpec (condHolds 2 (cmpSpec v 4096)) 4096 v) 0x38e38e38e38e38f).2.toNat ≤ 56 := by
  rw [mulResult_snd_toNat]
  have small : (cmovSpec (condHolds 2 (cmpSpec v 4096)) 4096 v).toNat ≤ 4096 := by
    unfold cmovSpec
    split
    · rename_i less
      rw [condHolds_2,X86Proofs.Refine.cmpSpec_CF] at less
      simp at less
      omega
    · decide
  simp only [BitVec.reduceToNat]
  omega

theorem ofile16Nat (valid : Fcntl.Valid n) :
    (ofilePointer n + 16).toNat = 0x211d70 + 24 * (n.toNat - 1) := by
  have e := ofile_nat n valid
  have l := valid.2
  bv_omega

theorem ofile16Inputs (valid : Fcntl.Valid n) :
    Inside Inputs (ofilePointer n + 16) 8 := by
  have e := ofile16Nat valid
  have l := valid.2
  exact (show Inside Workspace (ofilePointer n + 16) 8 from
    ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩).mono fun _ => Workspace.input

theorem DentsLookup.initialize (h : DentsLookup rs m n x) (v : Addr) (le : v.toNat ≤ 56) :
    DentsBase rs m n (memStore (memStore x.ram 0x123fed8 rs[7]) 0x123fec8 v) := by
  refine ⟨?_,?_,?_,?_⟩
  · constructor
    all_goals
      refine (read_past _ _ _ _ _ (by decide)).trans ?_
      refine (read_past _ _ _ _ _ (by decide)).trans ?_
      first | exact h.saved.dst | exact h.saved.file | exact h.saved.bx
            | exact h.saved.stride | exact h.saved.ret
  · exact (read_past _ _ _ _ _ (by decide)).trans (word64_at _ _ _)
  · rw [word64_at]
    exact le
  · have fr := scratch_store (rs[7]) h.frame (a := 0x123fed8) (by decide) (by decide)
    exact (scratch_store v fr (a := 0x123fec8) (by decide) (by decide)).mono fun _ hp => hp.2.1

theorem DentsLookup.start (h : DentsLookup rs m n x) (valid : Fcntl.Valid n) :
    Framed.Proof 11 x (DentsLoop rs m n 0) := by
  have bp := h.bp
  have e := ofile_nat n valid
  have upper := valid.2
  have addr : (ofilePointer n + 8).toNat = 0x211d68 + 24 * (n.toNat - 1) := by bv_omega
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ ip204410 rfl sameMx rfl) with [bp,h.proc]
  · slot_guard [bp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip204414 rfl sameMx rfl) with [Direct.Form.cmpImm32]
  slot_avoid_step (stamp _ _ ip20441b rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip204420 rfl sameMx rfl) with [Direct.Form.cmov64,StatusFlags.ofRFLAGS_store]
  slot_avoid_step (stamp _ _ ip204424 rfl sameMx rfl) with [Direct.Form.imm64]
  slot_avoid_step (stamp _ _ ip20442e rfl sameMx rfl) with [Direct.Form.mul64,Direct.NanoTime.Sys.highPart]
  slot_avoid_step (stamp _ _ ip204431 rfl sameMx rfl) with [bp]
  · slot_guard [bp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip204435 rfl sameMx rfl) with [h.file,Direct.Form.load32X,Direct.Form.zeroLoad]
  · exact (show Inside Workspace (ofilePointer n + 8) 4 from
      ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ ip204439 rfl sameMx rfl) with [h.file]
  · exact ofile16Inputs valid
  slot_avoid_step (stamp _ _ ip20443d rfl sameMx rfl) with []
  refine AvoidCert.jump (stamp _ _ ip20443f rfl sameMx rfl) 0x204461
    (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,by simpa using h.sp,by simpa using h.bp,by simp,
    by decide,?_⟩
  exact h.initialize _ (dentsLimit x.regs[15])

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
