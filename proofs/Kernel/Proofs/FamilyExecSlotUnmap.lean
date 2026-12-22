import Kernel.Proofs.FamilyExecCommitReplay
import Kernel.Proofs.FamilyExecCommitUnmap
import Kernel.Proofs.FamilyExecCommitEpilogue
import Kernel.Proofs.FamilyVmPhysReload
import Kernel.Proofs.FamilyVmPhysJournalUnmap
import Kernel.Proofs.RunGuardPhysicalUnmapJournal

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Registry.PC
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal := PhysicalJournal.above lo hi

leaf_journal_at Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ImageCommitStart.save
leaf_journal_at Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execUnmapSetup
leaf_journal_at Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execLoadSetup

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecJournal

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.UserAlloc.Vm (PRRun preloadRunJ PLogR)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {x : View} {i : Fin 16} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {b a c : PlatformState} {k j n l : Nat} {ip : Addr}

variable [Kernel.Proofs.NetworkConfig]

theorem ImageCommitStart.unmapS (h : ImageCommitStart i x)
    (layout : Direct.UserMap.LayoutWords x.ram) (tree : Direct.UserState.Tree x.ram i)
    (active : Direct.UserMap.current x.ram i = true)
    (root : memLoad x.ram (Direct.UserMap.cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    PRRun i 131115 x (Direct.RoleLoader.ElfCall i 0x123fe40 0x201c36 x) := by
  have start : PRRun i 12 x (Direct.RoleLoader.UnmapCall 0x123fe40 x) :=
    (PRRun.cert i (ExecJournal.save h)).bind (m := 5) fun _ p => PRRun.cert i (ExecJournal.execUnmapSetup p)
  refine start.bind (m := 131103) fun y call => ?_
  have caller := call.caller Direct.RoleLoader.exec_stack h.arg layout tree (fun _ => root)
  have same : Direct.UserMap.current y.ram i = true :=
    (call.current Direct.RoleLoader.exec_stack i).trans active
  have reset := (Registry.PC.UnmapJournal.Checked.SlotModel.UserMap.user_unmap_all caller).mono
    (T := NetRun.DenialVisit.Widen Registry.PC.Journal.kept) fun _ hp => .inl hp
  rw [ite_eq_left same] at reset
  refine (PRRun.cert i reset).bind (m := 6) fun z done => ?_
  have sp := done.sp.trans (ite_eq_left same)
  have area : Inside Inputs z.regs[4] 8 := sp.symm ▸ caller.returnWord
  have rd : memLoad z.ram z.regs[4] 64 = 0x2016ef := sp.symm ▸ done.fetch
  refine (preloadRunJ (done.pc.trans (ite_eq_left same)) (done.root same) area rd
    caller.target).bind (m := 4) fun r back => ?_
  have rsp : r.regs[4] = 0x123fe40 + 16 := by rw [back.sp,sp]; rfl
  exact (PRRun.cert i (ExecJournal.execLoadSetup back.pc rsp)).weaken fun _ load =>
    Direct.RoleLoader.elf_call Direct.RoleLoader.exec_stack h.arg h.ret call done
      (execLoadBack back load)

theorem ExecImageVisit.unmapPlanS (v : ExecImageVisit w e sig b k i j a n l c)
    (cut : CommitInput w e sig b k i ip j a) :
    Resume.PlanCost e sig (PLogR w e sig) 131115 l c (ExecUnmapped w e sig b i l c) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have plan := v.call.unmapS v.resources.io.data (v.selected.image.slots i)
    (v.activeFrom cut) (v.rootFrom cut)
  refine (plan.run (i := l) (sig := sig) (kernelHandler here.boot.2.1)
    v.selected.ready v.selected.kernel (.refl _) v.selected.root).history.weaken ?_
  rintro _ _ ⟨path,elapsed,rd,sd,kd,dd,call⟩
  exact ⟨path.map fun _ _ _ _ _ h => PLogR.vm (model := b) h,elapsed,rd,sd,kd,dd,call⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
