import Kernel.Proofs.UserFaultCheckedRound
import Kernel.Proofs.ScheduleRunIdleTry
import Kernel.Proofs.AssemblySliceCostInvalid
import Kernel.Proofs.RunGuardCost

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k first : Nat} {ret : Addr} {base b : PlatformState}

theorem boot_idle {p : Addr} (hp : BootPT.area p) : IdleOutside p := by
  refine ⟨Direct.Inputs.tables hp,fun hit => ?_⟩
  unfold BootPT.area at hp
  unfold Window at hit
  omega

theorem idle_scan {p : Addr} (hp : IdleOutside p) : OutsideScan p :=
  ⟨hp.1,by have := hp.2; unfold Window at *; omega⟩

theorem idleEntryCert {x : View} (none : ScanReturn false ret 0xffffffff x) :
    Registry.PC.Journal.Cert 10 x (fun z => IdlePoll ret z ∧ Frame OutsideScan x.ram z.ram) := by
  have ax : x.regs[0].setWidth 32 = 0xffffffff := by rw [none.ax]; rfl
  have miss := Registry.PC.Journal.Checked.SlotModel.Schedule.no_slot none.pc ax
  have start : Registry.PC.Journal.Cert 9 x (fun y =>
      IdleHead ret y ∧ Frame OutsideScan x.ram y.ram) := by
    refine Registry.PC.Journal.Cert.bind (m := 6) miss ?_
    intro y h
    have top : y.regs[4] = 0x123ff20 := h.sp.trans none.sp
    have word : memLoad y.ram 0x123ff48 64 = ret := by rw [h.mem]; exact none.outer
    apply Registry.PC.Journal.Cert.weaken (idle_head h.pc top (h.tf.trans none.tf) word)
    rintro z ⟨hd,fr⟩
    rw [h.mem] at fr
    exact ⟨hd,fr⟩
  refine Registry.PC.Journal.Cert.bind (m := 1) start ?_
  rintro y ⟨head,fr⟩
  exact Registry.PC.Journal.Cert.weaken (idle_call head) fun _ post => ⟨post.1,fr.trans post.2⟩

theorem idleRepeatCert {x : View} (none : ScanReturn true ret 0xffffffff x) :
    Registry.PC.Journal.Cert 4 x (fun z => IdlePoll ret z ∧ Frame OutsideScan x.ram z.ram) := by
  have start : Registry.PC.Journal.Cert 3 x (fun y =>
      IdleHead ret y ∧ Frame OutsideScan x.ram y.ram) := by
    apply Registry.PC.Journal.Cert.weaken (idle_miss none)
    rintro y ⟨hd,mem⟩
    exact ⟨hd,by rw [mem]; exact Frame.refl _⟩
  refine Registry.PC.Journal.Cert.bind (m := 1) start ?_
  rintro y ⟨head,fr⟩
  exact Registry.PC.Journal.Cert.weaken (idle_call head) fun _ post => ⟨post.1,fr.trans post.2⟩

theorem idleReturnCert {x : View} {v : Fin 16}
    (pick : ScanReturn true ret (SysTransition.slotNum v) x) :
    Registry.PC.Journal.Cert 9 x (fun z => IdleChosen v ret z ∧ z.ram = x.ram) := by
  refine Registry.PC.Journal.Cert.bind (m := 6) (idle_hit pick) ?_
  rintro y ⟨pc,bx,sp,mem⟩
  obtain ⟨save,resume⟩ := pick.head rfl
  have code := idle_unwind (ret := ret) pc bx sp (by rw [mem]; exact save)
    (by rw [mem]; exact resume) (by rw [mem]; exact pick.outer)
  exact Registry.PC.Journal.Cert.weaken code fun _ out => ⟨out.1,out.2.trans mem⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
