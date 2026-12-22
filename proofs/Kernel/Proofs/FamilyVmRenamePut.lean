import Kernel.Proofs.FamilyVmRenameChild
import Kernel.Proofs.FamilyPathsRemovePut

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (poolWords RuntimeTables)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open Resolve (parentEa)
open Paths (inodeArea inodeWrite)
open Paths.Remove (Room Change detached)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {n : Ram} {x v : View} {t : Nat}

structure PutCall (t : Nat) (n : Ram) (v : View) : Prop where
  pc : v.pc = 0x204cd2
  sp : v.regs[4] = 0x123fee0
  arg : v.regs[7].setWidth 32 = BitVec.ofNat 32 t
  ram : v.ram = detached n t

theorem clearTarget (pc : x.pc = 0x204cc4) (ht : t < 256)
    (off : x.regs[12] = BitVec.ofNat 64 (8296*t))
    (bx : x.regs[3] = (BitVec.ofNat 32 t).setWidth 64) (sp : x.regs[4] = 0x123fee0) :
    PhysicalJournal.Cert 2 x (fun v => PutCall t x.ram v ∧ KeepsRegs [7] x.regs v.regs) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip204cc4 rfl unchanged rfl) with [off,parentEa]
  · exact (inodeArea ht).sub 24 8 (by decide)
  · exact inodeWrite (off := 24) (v := 0#64) ht (by decide)
  jstep (markOther _ _ ip204cd0 rfl unchanged rfl) with [Direct.Form.move32,bx,narrow]
  apply AvoidCert.done
  refine ⟨⟨rfl,by simp [sp],by simp,by simp [detached]⟩,?_⟩
  intro j hj free
  simp at free
  simp (disch := omega)

theorem putTail (lo : 4 ≤ t) (ht : t < 256) (old : RuntimeTables w n) {y : View}
    (pc : y.pc = 0x2032e0) (sp : y.regs[4] = 0x123fed8)
    (arg : y.regs[7].setWidth 32 = BitVec.ofNat 32 t)
    (ram : y.ram = memStore (detached n t) 0x123fed8 (0x204cd7#64)) {bp : Addr}
    (hbp : y.regs[5] = bp) :
    PhysicalJournal.Cert (Direct.FsRecovery.Inode.cost (memStore (detached n t) 0x123fed8 (0x204cd7#64))
      0x123fed8 bp t) y (fun z => z.pc = 0x204cd7 ∧ z.regs[4] = 0x123fee0 ∧
        KeepsRegs [0,1,2,4,6,7] y.regs z.regs ∧ Change t 0x123fed8 n z.ram ∧
        z.ram = SlotModel.FsRecovery.Inode.output (memStore (detached n t) 0x123fed8 (0x204cd7#64))
          0x123fed8 bp t) := by
  have room : Room 0x123fed8 := ⟨by decide,by decide⟩
  have start : Change t 0x123fed8 n (memStore (detached n t) 0x123fed8 (0x204cd7#64)) :=
    (Change.detach n lo ht room).trans (Change.call _ t room 0x204cd7)
  have inv := (start.effect.tables old).boot.fs
  have code := ReapJournal.Checked.SlotModel.FsRecovery.Inode.ramfs_inode_put_exact
    (words := poolWords) (dest := 0x204cd7#64) ht (by decide)
    (by rw [ram]; exact inv) room.stack (by decide) pc sp arg (by rw [ram]; exact word64_at _ _ _)
  rw [ram,hbp] at code
  refine code.weaken ?_
  rintro z ⟨out,exact⟩
  refine ⟨out.pc,by rw [out.sp]; rfl,out.regs,?_,exact⟩
  have e := out.effects
  rw [ram,hbp] at e
  exact start.trans (Change.put lo ht room e)

theorem PutCall.run (h : PutCall t n v) (lo : 4 ≤ t) (ht : t < 256) (old : RuntimeTables w n) :
    PhysicalJournal.Cert (Direct.FsRecovery.Inode.cost (memStore (detached n t) 0x123fed8 (0x204cd7#64))
      0x123fed8 v.regs[5] t + 1) v (fun y => y.pc = 0x204cd7 ∧ y.regs[4] = 0x123fee0 ∧
        KeepsRegs [0,1,2,4,6,7] v.regs y.regs ∧ Change t 0x123fed8 n y.ram ∧
        y.ram = SlotModel.FsRecovery.Inode.output (memStore (detached n t) 0x123fed8 (0x204cd7#64))
          0x123fed8 v.regs[5] t) := by
  have sp8 : v.sp - 8 = 0x123fed8#64 := by simp [View.sp,View.reg,h.sp]
  refine AvoidCert.call (markOther _ _ ip204cd2 rfl unchanged rfl) 0x2032e0 0x204cd7
    (by decide +kernel) rfl (by decide) h.pc ?_ ?_ ?_
  · rw [sp8]
    slot_guard []
  · rw [sp8]
    exact PhysicalJournal.above (by decide) (by decide)
  rw [sp8]
  refine (putTail lo ht old rfl (by simp [View.put]) (by simp [View.put,h.arg]) (by simp [h.ram])
    (by simp [View.put])).weaken ?_
  rintro z ⟨pc,sp,keep,ch,out⟩
  have first : KeepsRegs [0,1,2,4,6,7] v.regs (v.put 4 0x123fed8#64) := by
    intro j hj free
    simp at free
    simp (disch := omega) [View.put]
  exact ⟨pc,sp,first.trans keep,ch,out⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename
