import Kernel.Proofs.BootContinuationSlotSite
import Kernel.Proofs.FxStateSave

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
open FxState

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.lazyWhnfCore false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {m : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem Replayed.fxSave (hw : valid w) (s : BusCpu) (i : Fin 16) (st : UInt8) (older : Events)
    (fr : AgreeOn (regular w) m s.external.ram) :
    Replayed w older m (saveResult s i) (saveResult (UserInstr.perturb s st m older) i) := by
  rw [saveResult_perturb]
  have frame : Frame (regular w) s.external.ram m := fr
  refine ⟨rfl,rfl,rfl,saveRam_pair s i frame,?_⟩
  intro p hp
  exact saveRam_keep s i m p fun hit => hp (regularSupport hw
    (.inr (.inr (.inl (Save.region_workspace i hit)))))

omit [Kernel.Proofs.NetworkConfig] in
theorem Reexec.fxSave (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (cpu : @Schedule.Input (bindAt e b) (input e b)) (pc : b.cpu.RIP = 0x2074b0)
    (i : Fin 16) (src : b.cpu.GPR[7] = FxState.slot i) :
    Reexec w e b (saveResult (input e b) i) := by
  letI : Bindings := bindAt e b
  intro older m st fr
  have alternate := cpu.perturbed st older (regularFrame (y := b) hw fr)
  exact ⟨_,save_step alternate pc i src (Save.canonical he b),
    Replayed.fxSave hw (input e b) i st older fr⟩

theorem ModelReplay.fxSave (ready : SlotModel.Ready w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b)) (pc : b.cpu.RIP = 0x2074b0)
    (i : Fin 16) (src : b.cpu.GPR[7] = FxState.slot i) :
    ModelReplay w e sig k b := by
  intro s source start model J x ctx
  have matchView := view_raise (sig k) b
  have regs : (raiseSignal (sig k) b).cpu.GPR = b.cpu.GPR := congrArg View.regs matchView
  exact ModelReplay.reexec
    (Reexec.fxSave ready.world ctx.boot.2.1 ((ready.raise _).cpuInput clear)
      ((congrArg View.pc matchView).trans pc) i (by rw [regs]; exact src)) ctx

end Kernel.Proofs.Direct.BootPair
