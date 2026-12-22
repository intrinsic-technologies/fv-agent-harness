import Kernel.Proofs.FamilyPathsRemoveResolved

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {q : Kind} {rs : Regs} {m : Ram} {x : View} {r : Addr}

theorem status (pc : x.pc = q.pc 42) :
    PhysicalJournal.Cert 2 x (fun y =>
      y.pc = (if x.regs[0] = 0 then q.pc 62 else q.pc 47) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  cases q
  case' rmdir =>
    jstep (markOther _ _ ip2047ea rfl unchanged rfl) with []
    refine AvoidCert.jcc (markOther _ _ ip2047ed rfl unchanged rfl) 0x2047fe 0x2047ef
      (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  case' unlink =>
    jstep (markOther _ _ ip20498a rfl unchanged rfl) with []
    refine AvoidCert.jcc (markOther _ _ ip20498d rfl unchanged rfl) 0x20499e 0x20498f
      (by decide) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  all_goals
    simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq]
    rfl

theorem Exit.restore (h : Exit rs m) (pc : x.pc = q.pc 47)
    (sp : x.regs[4] = 0x123ff00) (stride : x.regs[15] = rs[15])
    (ax : x.regs[0] = r) (ram : x.ram = m) :
    PhysicalJournal.Cert 4 x (PathReturn rs r m) := by
  subst m r
  apply AvoidCert.atPc pc
  cases q
  case' rmdir =>
    jstep (markOther _ _ ip2047ef rfl unchanged rfl) with [sp]
    jstep (markOther _ _ ip2047f3 rfl unchanged rfl) with [sp]
    · slot_guard [sp]
    jstep (markOther _ _ ip2047f4 rfl unchanged rfl) with [sp]
    · slot_guard [sp]
    refine AvoidCert.retTo (markOther _ _ ip2047f5 rfl unchanged rfl)
      0x200cae (by decide) rfl ?_ ?_ ?_
    all_goals try direct_normalize
    · slot_guard [sp]
    · exact h.ret
  case' unlink =>
    jstep (markOther _ _ ip20498f rfl unchanged rfl) with [sp]
    jstep (markOther _ _ ip204993 rfl unchanged rfl) with [sp]
    · slot_guard [sp]
    jstep (markOther _ _ ip204994 rfl unchanged rfl) with [sp]
    · slot_guard [sp]
    refine AvoidCert.retTo (markOther _ _ ip204995 rfl unchanged rfl)
      0x200cae (by decide) rfl ?_ ?_ ?_
    all_goals try direct_normalize
    · slot_guard [sp]
    · exact h.ret
  all_goals
    apply AvoidCert.done
    exact ⟨rfl,by simp,by simp,by simp [h.saved],by simp [stride],rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
