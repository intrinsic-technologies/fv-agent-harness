import Kernel.Proofs.FamilyPathsRemoveEmpty
import Kernel.Proofs.FamilyPathsRemoveEffects
import Kernel.Proofs.FamilyPathsMkdirIdentify
import Kernel.Proofs.FamilyPathsResolveDotBranch

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.SlotModel.FsRun.Open.Rollback (unlinked)
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Direct.LoaderBoundary (AvoidCert Avoids)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {q : Kind} {i : Fin 16} {rs : Regs} {m : Ram} {x : View} {j : Nat}

theorem ip204a03 : SlotModel.Site 0x204a03 (Form.legacyStoreImm32 (.base 2 (.d32 0x222afc)) 0) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip204a9d : SlotModel.Site 0x204a9d (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl,Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip204a9f : SlotModel.Site 0x204a9f (Form.jmp32 0xfffffeeb) :=
  ⟨Form.jmp32_ok _,Form.jmp32_local _,by decide +kernel,by intro s t; rfl⟩

def Kind.success : Kind → Addr
  | .rmdir => 0x2048e1
  | .unlink => 0x204a9d

theorem Selected.clear (h : Selected .unlink i rs m j x) (pc : x.pc = 0x204a03) (hi : j < 256) :
    PhysicalJournal.Cert 1 x (fun y => y.pc = 0x204a0d ∧ Selected .unlink i rs (unlinked m j) j y) := by
  have ea : x.regs[Kind.unlink.offsetReg] + 0x222afc#64 = inodeAddr j + 28#64 := by
    rw [h.offset,linkEa]
  have area : Inside Workspace (x.regs[Kind.unlink.offsetReg] + 0x222afc#64) 4 := by
    rw [ea]
    exact (inodeArea hi).sub 28 4 (by decide)
  have safe : Avoids (Widen Journal.kept)
      (Write.store (x.regs[Kind.unlink.offsetReg] + 0x222afc#64) 0#32).journal := by
    rw [ea]
    exact inodeWrite (off := 28) (v := 0#32) hi (by decide)
  have mem : memStore x.ram (x.regs[Kind.unlink.offsetReg] + 0x222afc#64) 0#32 = unlinked m j := by
    rw [ea,h.ram]
    rfl
  refine AvoidCert.issue (markOther _ _ ip204a03 rfl unchanged rfl) pc area
    (fun _ => safe) fun _ => ?_
  apply AvoidCert.done
  refine ⟨?_,⟨h.sp,h.bp,h.bx,h.stride,mem⟩,h.index,h.offset⟩
  change x.pc + 10 = _
  rw [pc]
  rfl

theorem Selected.detach (h : Selected .rmdir i rs m j x) (pc : x.pc = 0x2048d1) (hi : j < 256) :
    PhysicalJournal.Cert 1 x (fun y => y.pc = 0x2048dc ∧ Selected .rmdir i rs (detached m j) j y) := by
  have ea : x.regs[Kind.rmdir.offsetReg] + 0x222af8#64 = inodeAddr j + 24#64 := by
    rw [h.offset,Resolve.parentEa]
  have area : Inside Workspace (x.regs[Kind.rmdir.offsetReg] + 0x222af8#64) 8 := by
    rw [ea]
    exact (inodeArea hi).sub 24 8 (by decide)
  have safe : Avoids (Widen Journal.kept)
      (Write.store (x.regs[Kind.rmdir.offsetReg] + 0x222af8#64) 0#64).journal := by
    rw [ea]
    exact inodeWrite (off := 24) (v := 0#64) hi (by decide)
  have mem : memStore x.ram (x.regs[Kind.rmdir.offsetReg] + 0x222af8#64) 0#64 = detached m j := by
    rw [ea,h.ram]
    rfl
  refine AvoidCert.issue (markOther _ _ ip2048d1 rfl unchanged rfl) pc area
    (fun _ => safe) fun _ => ?_
  apply AvoidCert.done
  refine ⟨?_,⟨h.sp,h.bp,h.bx,h.stride,mem⟩,h.index,h.offset⟩
  change x.pc + 11 = _
  rw [pc]
  rfl

theorem Exit.success (h : Exit rs m) (pc : x.pc = q.success) (sp : x.regs[4] = 0x123ff00)
    (stride : x.regs[15] = rs[15]) (ram : x.ram = m) :
    PhysicalJournal.Cert (2+4) x (PathReturn rs 0 m) := by
  have jump : PhysicalJournal.Cert 2 x (fun y => y.pc = q.pc 47 ∧
      y.regs[4] = 0x123ff00 ∧ y.regs[15] = rs[15] ∧ y.regs[0] = 0 ∧ y.ram = m) := by
    apply AvoidCert.atPc pc
    cases q
    case' rmdir =>
      jstep (markOther _ _ ip2048e1 rfl unchanged rfl) with []
      refine AvoidCert.jump (markOther _ _ ip2048e3 rfl unchanged rfl) 0x2047ef
        (by decide +kernel) (by decide) rfl (.done ?_)
    case' unlink =>
      jstep (markOther _ _ ip204a9d rfl unchanged rfl) with []
      refine AvoidCert.jump (markOther _ _ ip204a9f rfl unchanged rfl) 0x20498f
        (by decide +kernel) (by decide) rfl (.done ?_)
    all_goals exact ⟨rfl,by simp [sp],by simp [stride],by simp,ram⟩
  refine jump.bind (m := 4) ?_
  rintro y ⟨rip,stack,keep,ax,mem⟩
  exact h.restore rip stack keep ax mem

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
