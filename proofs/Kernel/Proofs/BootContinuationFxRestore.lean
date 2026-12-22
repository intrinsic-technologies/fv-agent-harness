import Kernel.Proofs.BootContinuationSlotSite
import Kernel.Proofs.FxStateReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {m n : Ram} {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem Replayed.readOnly (st : UInt8) (older : Events) (same : t.external.ram = n)
    (fr : AgreeOn (regular w) m n) :
    Replayed w older m t (UserInstr.perturb t st m older) :=
  ⟨rfl,rfl,rfl,same.symm ▸ fr,fun _ _ => rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Reexec.fxRestore (hw : valid w) (h : @Schedule.Input (bindAt e b) (input e b))
    (pc : b.cpu.RIP = 0x2074c0) (i : Fin 16) (src : b.cpu.GPR[7] = FxState.slot i)
    (image : FxState.ValidSlot b.cpu.external i) :
    Reexec w e b (FxState.slotResult (input e b) i) := by
  letI : Bindings := bindAt e b
  let q := input e b
  have raw := (FxState.restore_slot h pc i src image).2.2.1
  have same : (FxState.slotResult q i).external.ram = b.cpu.external :=
    congrArg Uart.Bus.ram raw.bus
  intro older m st fr
  have support := regularFrame (y := b) hw fr
  have work : Frame Workspace b.cpu.external m :=
    support.mono fun _ hp => .inr (.inr (.inl hp))
  have valid : FxState.ValidSlot m i := by
    unfold FxState.ValidSlot
    rw [work.load (a := FxState.slot i + 24) (n := 32) (FxState.slot_part i 24 4 (by decide))]
    exact image
  have alt := h.perturbed st older support
  refine ⟨FxState.slotResult (UserInstr.perturb q st m older) i,
    (FxState.restore_slot alt pc i src valid).1,?_⟩
  rw [FxState.slotResult_perturb q i st m older work]
  exact Replayed.readOnly st older same fr

theorem ModelReplay.fxRestore (ready : SlotModel.Ready w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b)) (pc : b.cpu.RIP = 0x2074c0)
    (i : Fin 16) (src : b.cpu.GPR[7] = FxState.slot i)
    (image : FxState.ValidSlot b.cpu.external i) :
    ModelReplay w e sig k b := by
  intro s source start model J x ctx
  obtain ⟨_,_,_,_,mem,rip,_⟩ := raised_fields (sig k) b
  have regs : (raiseSignal (sig k) b).cpu.GPR = b.cpu.GPR :=
    congrArg View.regs (view_raise (sig k) b)
  exact ModelReplay.reexec (Reexec.fxRestore ready.world ((ready.raise _).cpuInput clear)
    (rip.trans pc) i (by rw [regs]; exact src) (mem.symm ▸ image)) ctx

end Kernel.Proofs.Direct.BootPair
