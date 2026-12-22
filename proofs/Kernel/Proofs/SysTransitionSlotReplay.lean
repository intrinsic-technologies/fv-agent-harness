import Kernel.Proofs.ScheduleRunParkSwitchGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c x : PlatformState} {k j n first : Nat} {o : StepObs} {op : Form}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem directGuard (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (ready : SlotModel.Ready w e a)
    (back : UserRun.TrapBacked a.cpu.external) (clear : ¬ Resume.Pending (raiseSignal (sig k) a))
    (site : SlotModel.Site a.cpu.RIP op) (guard : op.guard (view a)) :
    Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a) ∧
    Transport.ioStores FsRun.lm pin (traceWith e sig b) k (storesAt e (raiseSignal (sig k) a)) := by
  obtain ⟨c',o',edge',ret',_⟩ := Trap.ordinary ready back clear (Trap.Site.ofSlot site) guard
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge'.symm.trans edge)
  exact RunGuardCold.parkTrapGuard hb atK edge' (.inr ⟨op,ret'⟩)

end Kernel.Proofs.Direct.SlotModel.SysTransition
