import Kernel.Proofs.SlotModelFresh
import Kernel.Proofs.UserRunIssue
import Kernel.Proofs.UserAccessOrdinary

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b a c : PlatformState} {i : Fin 16} {k n : Nat} {ip f : Addr} {x : View}

theorem DataKept.ordinary (h : DataKept b c) (g : UserAccess.OrdinaryData b.cpu) :
    UserAccess.OrdinaryData c.cpu :=
  g.transfer h.ds h.es h.fs h.gs

theorem DataKept.call (e : PlatformEnv) (b : PlatformState)
    (signal : Option AsyncSignal) (n : Nat) (ip : Addr) :
    let a := raiseSignal signal b
    DataKept b (complete e a (UserRun.callResult (input e a) n ip)).1 := by
  apply (DataKept.raise b signal).trans
  unfold UserRun.callResult UserRun.normalExit
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Entry.Landed.selected (h : Entry.Landed w e i c) (ready : Ready w e c)
    (off : c.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0) : Selected w e i c :=
  ⟨ready,h.kernel,h.system,h.image,h.root,h.memory,off⟩

theorem Returned.support (h : Returned w b i x f c) : UserRun.Support w c :=
  ⟨h.present,h.precise⟩

theorem Returned.ordinary (h : Returned w b i x f c)
    (g : UserAccess.OrdinaryData b.cpu) :
    UserAccess.OrdinaryData c.cpu ∧ UserAccess.Ordinary c.cpu.SS ∧
      c.cpu.SS.is_64bit_mode_data_segment = some false ∧ c.cpu.SS.is_code = some false := by
  rw [h.ss]
  exact ⟨h.data.ordinary g,.loaded (d := 0x00cff3000000ffff) rfl rfl rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.SlotModel
