import Kernel.Proofs.Device
import Kernel.Proofs.BootImage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {o : StepObs}
variable {sig : SignalSchedule} {k : Nat} {t : BusCpu}

def Fixed (w : InitialWorld) (p : Addr) : Prop :=
  imm p ∨ w.inPayload 3 p ∨ ¬ DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p

omit [Kernel.Proofs.NetworkConfig] in
theorem fixed_disjoint (hw : valid w) (p : Addr) (hp : Fixed w p) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  rcases hp with hi | hp | hn
  · exact im_disjoint hw p hi
  · exact key_disjoint hw p hp
  · exact fun h => hn (.inr (.inr (.inr (.inr (.inr (.inl h))))))

structure Preserved (w : InitialWorld) (b : PlatformState) (t : BusCpu) : Prop where
  frame : Frame (Fixed w) b.cpu.external t.external.ram
  text : t.CPL = 0 → inText t.RIP
  masked : BitVec.extractLsb' 9 1 t.RFLAGS = 0#1

structure Intact (w : InitialWorld) (b c : PlatformState) : Prop where
  frame : Frame (Fixed w) b.cpu.external c.cpu.external
  text : c.cpu.CPL = 0 → inText c.cpu.RIP
  masked : interruptFlag c.cpu = 0#1

theorem initial_intact (hb : Booted pin w e b) : Intact w b b :=
  ⟨.refl _, fun _ => (executable_iff _).mp (boot_image hb).2.1, (entry hb).masked⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Intact.step (hw : valid w) (i : Intact w b c)
    (dma : c.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : c.nic.cfg.mmioBase = w.nicMmioBase)
    (h : BusStep e (raiseSignal (sig k) c) t) (h' : Preserved w c t) :
    Intact w b (complete e (raiseSignal (sig k) c) t).1 := by
  have eq := congrArg NicState.cfg (raised_fields (sig k) c).1
  exact ⟨i.frame.trans (h'.frame.trans (device_frame_on h.retire h.ram
    (eq.symm ▸ dma) (eq.symm ▸ bar) (fixed_disjoint hw))),h'.text,h'.masked⟩

abbrev Invariant :=
  InitialWorld → PlatformEnv → SignalSchedule → PlatformState → Nat → PlatformState → Prop

variable {I : Invariant}

end Kernel.Proofs.Direct
