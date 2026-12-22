import Kernel.Proofs.ScheduleRunJournalStack
import Kernel.Proofs.ScheduleRunJournalCalls
import Kernel.Proofs.RegistryPCJournalRestore
import Kernel.Proofs.ScheduleRunChangeCall
import Kernel.Proofs.ScheduleRunNextReturn
import Kernel.Proofs.ScheduleRunStartupArgs

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Direct
open Direct.SlotModel.Schedule (AtCall Locals RootTest AtRestore AtCurrent OwnerMiss
  ScanSaved ScanReady owner current setOwner setCurrent)
open Direct.Schedule (First procAddr)
open Direct.ProcessRun (fieldAddr)
open Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {i j : Fin 16} {x y : View} {m : Ram} {a : Addr}

theorem ofScheduler {n : Nat} {Q : View → Prop}
    (p : Direct.SlotModel.Schedule.Journal.Proof n x Q) : Cert n x Q := by
  induction p with
  | done h => exact .done h
  | issue site pc guard safe _ ih =>
    exact .issue ⟨⟨site.original,site.mxcsr⟩,site.skip⟩ pc guard safe ih

theorem Checked.SlotModel.Schedule.start (pc : x.pc = 0x20815d) (sp : x.regs[4] = 0x123ffd0) : Cert 7 x (First x) :=
  ofScheduler (Direct.SlotModel.Schedule.Journal.start pc sp)

theorem Checked.SlotModel.Schedule.call_pick (pc : x.pc = 0x201f30) (sp : x.regs[4] = 0x123ff48)
    (tf : x.regs[7] = 0x123ff50) : Cert 8 x (Direct.Schedule.Pick x) :=
  ofScheduler (Direct.SlotModel.Schedule.Journal.call_pick pc sp tf)

theorem Checked.SlotModel.Schedule.scan_enter (pc : x.pc = 0x208510) (sp : x.regs[4] = 0x123ff18) :
    Cert 8 x (ScanSaved x) :=
  ofScheduler (Direct.SlotModel.Schedule.Journal.scan_enter pc sp)

theorem Checked.SlotModel.Schedule.scan_seed (h : ScanSaved x y) : Cert 4 y (ScanReady x) :=
  ofScheduler (Direct.SlotModel.Schedule.Journal.scan_seed h)

theorem Checked.SlotModel.Schedule.save_call (h : OwnerMiss i m x) (old : owner m = (slotNum j).setWidth 32) :
    Cert 3 x (fun y => AtCall i m 0x2074b0 0x201f88 (procAddr j) y ∧
      y.regs[15] = procAddr i) :=
  ofScheduler (Direct.SlotModel.Schedule.Journal.save_call h old)

theorem Checked.SlotModel.Schedule.restore_call (pc : x.pc = 0x201f88) (sp : x.regs[4] = 0x123ff20)
    (dst : x.regs[15] = procAddr i) (saved : Locals i x.regs) :
    Cert 2 x (AtCall i x.ram 0x2074c0 0x201f90 (procAddr i)) :=
  ofScheduler (Direct.SlotModel.Schedule.Journal.restore_call pc sp dst saved)

theorem Checked.SlotModel.Schedule.root_call (h : RootTest i m x) (ne : current m ≠ (slotNum i).setWidth 32)
    (root : memLoad m (fieldAddr i 728) 64 = c6iMetalLayout.slotPml4 i) :
    Cert 2 x (AtCall i m 0x2074ec 0x201fad (c6iMetalLayout.slotPml4 i)) :=
  ofScheduler (Direct.SlotModel.Schedule.Journal.root_call h ne root)

theorem Checked.SlotModel.Schedule.segments_call (pc : x.pc = 0x201fad) (sp : x.regs[4] = 0x123ff20)
    (saved : Locals i x.regs) (fs : memLoad x.ram (fieldAddr i 736) 64 = a) :
    Cert 2 x (AtCall i x.ram 0x2074fa 0x201fba a) :=
  ofScheduler (Direct.SlotModel.Schedule.Journal.segments_call pc sp saved fs)

theorem Checked.SlotModel.Schedule.write_owner (pc : x.pc = 0x201f90) (sp : x.regs[4] = 0x123ff20)
    (saved : Locals i x.regs) : Cert 1 x (AtCurrent i (setOwner x.ram i)) :=
  ofScheduler (Direct.SlotModel.Schedule.Journal.write_owner pc sp saved)

theorem Checked.SlotModel.Schedule.write_current (pc : x.pc = 0x201fba) (sp : x.regs[4] = 0x123ff20)
    (saved : Locals i x.regs) (owned : owner x.ram = (slotNum i).setWidth 32) :
    Cert 1 x (AtRestore i (setCurrent x.ram i)) :=
  ofScheduler (Direct.SlotModel.Schedule.Journal.write_current pc sp saved owned)

registry_journal SlotModel.Schedule.boot_to_restore
registry_journal SlotModel.Schedule.test_current
registry_journal SlotModel.Schedule.zero_ax
registry_journal SlotModel.Schedule.fs_args
registry_journal SlotModel.Schedule.gs_args
registry_journal SlotModel.Schedule.scan_candidate_plan
registry_journal SlotModel.Schedule.select_save
registry_journal SlotModel.Schedule.saved_call
registry_journal SlotModel.Schedule.fresh_return

end Kernel.Proofs.Registry.PC.Journal
