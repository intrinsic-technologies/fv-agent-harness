import Kernel.Proofs.ScheduleRunIretPlan
import Kernel.Proofs.ScheduleRunTrapSwitch
import Kernel.Proofs.UserAccessReturn
import Kernel.Proofs.UserRunReady
import Kernel.Proofs.UserRunLanding
import Kernel.Proofs.UserRunTables
import Kernel.Proofs.SlotModelTrapState
import Kernel.Proofs.SlotModelReturnPlan
import Kernel.Proofs.ScheduleRunSource

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {b c : PlatformState} {ip usp f : Addr} {x : View} {m : Ram} {i : Fin 16} {o : StepObs}

theorem Control.frame (h : Control w e sig k b c o) :
    Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) b.cpu.external c.cpu.external := by
  obtain ⟨t,svc,eq⟩ := h.service
  have fr := svc.frame
  have mem : t.external.ram = (raiseSignal (sig k) b).cpu.external :=
    congrArg Uart.Bus.ram eq
  rw [mem,(raised_fields (sig k) b).2.2.2.2.1] at fr
  exact fr

theorem Control.support (h : Control w e sig k b c o) : UserRun.Support w c :=
  ⟨Nmi.livePresent h.ready.world h.ready.present h.frame,h.live.precise⟩

namespace UserReturn

omit [Kernel.Proofs.NetworkConfig] in
theorem Entered.ready (h : Entered i x ip usp c) (d : DataExit b c)
    (valid : UserInstr.Segments b.cpu) (data : UserAccess.OrdinaryData b.cpu) :
    UserRun.Ready i c := by
  refine ⟨h.source,⟨?_,?_,?_,?_⟩,?_,h.data,h.nonCode⟩
  · rw [d.ds]; exact data.ds.filtered valid.ds
  · rw [d.es]; exact data.es.filtered valid.es
  · rw [d.fs]; exact data.fs.invalidateBase valid.fs
  · rw [d.gs]; exact data.gs.invalidateBase valid.gs
  · rw [h.ss]; exact UserAccess.Ordinary.uss

omit [Kernel.Proofs.NetworkConfig] in
theorem Entered.conditions (h : Entered i x ip usp c) (d : DataExit b c)
    (support : UserRun.Support w c) (free : ¬ Resume.Pending c)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR)
    (gdt : WordAt b.cpu.external 0x1200018 0x00cf13000000ffff) :
    UserRun.Conditions w sig k c :=
  ⟨support,⟨h.nonCode,h.data,d.mxcsr.symm ▸ mx⟩,.clear free,
    UserRun.TableFrame.gdt (a := b) (c := c) d.descriptors gdt⟩

def TrapReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => SlotModel.Trap.Checked w e sig k b c o ∨
    Control w e sig k b c o ∧ MacLog.Replays e (raiseSignal (sig k) b) ∧ c.cpu.CPL = 3

theorem TrapReturn.run (h : TrapReturn w e sig k b c o) : RunEdge w e sig k b c o :=
  h.elim SlotModel.Trap.Checked.run fun a => .live a.1.live

theorem TrapReturn.modelReplay (h : TrapReturn w e sig k b c o) :
    BootPair.ModelReplay w e sig k b := by
  rcases h with step | action
  · exact step.modelReplay
  · exact action.1.replay

theorem TrapReturn.priv (h : TrapReturn w e sig k b c o) : b.cpu.CPL = 0 :=
  h.elim (fun a => a.priv.1) fun a => a.1.ready.core.priv

theorem ExitState.pauses (state : ExitState b) (seg : SlotModel.Trap.Segments c)
    (data : SlotModel.DataKept b c)
    (path : Span e sig (SlotModel.Trap.Interruption w e sig) k b j c) : ExitState c := by
  have checked : Span e sig (SlotModel.Trap.Checked w e sig) k b j c :=
    path.map fun _ _ _ _ _ pause => .inl pause
  have roles := SlotModel.Trap.Checked.stackRoles checked state.nonCode state.flatStack
  exact ⟨seg,data.segments state.data,roles.1,roles.2⟩

end UserReturn
end Kernel.Proofs.Direct.Schedule
