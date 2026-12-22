import Kernel.Proofs.FamilyVmRenameMiddle

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs (inoId inoNlink inoParent)
open Kernel.Proofs.Registry.PC
open Direct.LoaderBoundary (AvoidCert)
open Paths (PathResultF PathEffectF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {rs : Regs} {m n : Ram} {x : View} {base : Regs}

theorem rootProbe (id : inoId n 1 ≠ 0) (link : inoNlink n 1 ≠ 0)
    (parent : inoParent n 1 = BitVec.ofNat 32 0) (h : Child.Cursor base n 0 1 x)
    (pc : x.pc = 0x204940) (cl : x.regs[1].setWidth 8 = 1) :
    PhysicalJournal.Cert (2+(2+2)) x (fun y =>
      y.pc = 0x204951 ∧ y.regs[1].setWidth 8 = 1 ∧ Child.Inner base n 0 y) := by
  refine (h.idTest pc (by decide)).bind ?_
  rintro y ⟨ypc,yregs,yram⟩
  have hy := h.same yregs yram
  refine (hy.linkTest (ypc.trans (ite_eq_right id)) (by decide)).bind ?_
  rintro z ⟨zpc,zregs,zram⟩
  have hz := hy.same zregs zram
  refine (hz.parentTest (zpc.trans (ite_eq_right link)) (by decide)).weaken ?_
  rintro u ⟨upc,uregs,uram⟩
  refine ⟨upc.trans (ite_eq_left parent),by rw [uregs,zregs,yregs]; exact cl,
    (hz.same uregs uram).inner⟩

theorem rootStage (rt : RuntimeTables w n) :
    ∀ x, Live rs m x → x.ram = n → x.pc = 0x204cac → x.regs[3] = (BitVec.ofNat 32 0).setWidth 64 →
      PhysicalJournal.Cert (1+(3+(4+((2+(2+2))+(8+7))))) x (PathResultF rs m) := by
  intro x h ram pc bx
  have key := (callTables rt).boot.key
  refine (Child.arg pc h.sp h.bp bx).bind ?_
  rintro v ⟨arg,_⟩
  refine arg.call.bind ?_
  rintro u ⟨upc,inner⟩
  rw [ram] at inner
  refine (inner.start upc).bind ?_
  rintro c ⟨cpc,cl,cur⟩
  refine (rootProbe (by rw [key.dir_id]; decide) (by rw [key.dir_nlink]; decide)
    (by rw [key.dir_parent]; rfl) cur cpc cl).bind ?_
  rintro z ⟨zpc,zcl,zin⟩
  refine (zin.leave zpc (.inr rfl) zcl).bind ?_
  rintro y ⟨ypc,yax,ysp,ybp,_,yram⟩
  exact (h.call ram ysp ybp yram).exit (ypc.trans (ite_eq_right (by decide)))
    (by rw [yax (by decide)]; decide)

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename
