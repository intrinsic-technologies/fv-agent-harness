import Kernel.Proofs.SysTransitionLive
import Kernel.Proofs.BootContinuationAttempt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {tail source : PlatformEnv} {x y : PlatformState}
  {boot : GrubBoot.State} {m : Ram} {i : Fin 16} {f : Addr}
  {sig : SignalSchedule} {k : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem sysret_attempt (rel : BootPair.Rel w boot m x y)
    (shift : GrubBoot.Suffix source tail boot) (h : ReturnAt w tail y i f) :
    BootPair.Attempt w boot m source tail x y := by
  have cpu : @Schedule.Input (bindAt source x) (input source x) := by
    have bind : bindAt source x = bindAt tail y := rel.bindings shift
    rw [bind,rel.inputSuffix shift]
    letI : Bindings := bindAt tail y
    refine ⟨slot_arm h.cpu _ _ (rel.support.mono fun _ hp => .inr (.inl hp)),
      h.cpu.code.frame (rel.support.mono fun _ hp => .inl hp),?_⟩
    intro p hp
    change (peek x.cpu.external p).isSome
    rw [rel.support p (.inr (.inr hp))]
    exact h.cpu.present p hp
  have ready : ReturnReady (input source x) := by
    rw [rel.inputSuffix shift]
    have r := h.ready
    exact ⟨r.cr0,r.cr4,r.lma,r.sce,r.star,r.kernel,r.cs,r.ss,r.low⟩
  have left := uniform_sysret cpu ready (rel.matches.pc.trans h.pc)
  refine .inr ⟨_,_,left.1,h.bus,?_,fun _ => left.noMmio h.world⟩
  refine ⟨rel.trace,?_,rfl,rfl,rel.mem,rel.outside⟩
  rw [rel.inputSuffix shift]
  rfl

theorem ReturnAt.modelReplay (h : ReturnAt w tail (raiseSignal (sig k) y) i f) :
    BootPair.ModelReplay w tail sig k y := by
  intro boot source start model J x ctx
  exact sysret_attempt (ctx.rel.raise (sig k)) ctx.suffix h

end Kernel.Proofs.Direct.SysTransition
