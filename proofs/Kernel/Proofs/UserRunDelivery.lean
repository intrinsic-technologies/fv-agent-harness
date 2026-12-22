import Kernel.Proofs.UserRunSource
import Kernel.Proofs.UserRunStage
import Kernel.Proofs.UserRunDebug
import Kernel.Proofs.RunNmiReplay
import Kernel.Proofs.BootContinuationNmi

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a b c : PlatformState} {i : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.delivered (h : Source i a) (he : EnvValid c6iMetalLayout e)
    (take : TakeNmi (input e a)) : RunNmi.Delivered e a i :=
  RunNmi.user h.slot he h.memory.nmi h.loaded h.roles.ss h.roles.stack h.roles.valid
    take.event take.mov take.free h.aet take.single take.task take.breakpt take.busLock

omit [Kernel.Proofs.NetworkConfig] in
theorem delivery (h : RunNmi.Delivered e a i) : BootPair.Delivery e a := by
  letI : Bindings := bindAt e a
  intro m st older f
  exact (h.prepared.region ⟨m,st,[],[]⟩ (a.cpu.traceEventsRev ++ older) f).step

omit [Kernel.Proofs.NetworkConfig] in
theorem entry_of_delivery (h : RunNmi.Delivered e a i) :
    NmiEntry i e a (RunNmi.enter (input e a)) :=
  ⟨rfl,h.alternate⟩

theorem Source.nmi (h : Source i c) (atK : RunSecurity.At I w e sig b k c)
    (prior : Resume.Pending c → ∃ j < k, sig j = some .nmi)
    (take : TakeNmi (input e (raiseSignal (sig k) c))) :
    let a := raiseSignal (sig k) c
    let t := RunNmi.enter (input e a)
    RunNmi.Delivered e a i ∧ Retired w e sig k c i t ∧ NmiEntry i e a t ∧
      BootPair.ModelReplay w e sig k c ∧ UserMemory (complete e a t).1.cpu.external := by
  have delivered := (h.raise (sig k)).delivered atK.boot.2.1 take
  have entry := entry_of_delivery delivered
  have r := of_nmi (w := w) atK.boot.1 take prior delivered.step entry.2
  exact ⟨delivered,r,entry,BootPair.ModelReplay.nmiDelivery (delivery delivered),
    r.memory atK h.memory (nmi_backing e _)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.start (h : Source i a) (he : EnvValid c6iMetalLayout e) :
    TakeNmi (input e a) ∨ CanFetch e a ∨ DebugTrap e a ∨
      (UserGap e a ∧ Synchronous i e a) := by
  by_cases take : TakeNmi (input e a)
  · exact .inl take
  right
  letI : Bindings := bindAt e a
  let s := input e a
  have machine := h.slot.machine he
  have d := h.dispatch e
  rcases UserFault.debug_cases (s := resetStepFields s) machine.env h.roles.flat
    machine.lma h.slot.system.dr7 s.Branch_Taken with pass | fault | gap
  · exact .inl fun bus es => ⟨d.replay take bus es,pass bus es⟩
  · exact .inr (.inl fun bus es => ⟨d.replay take bus es,fault bus es⟩)
  · have tag : UserFault.debugGap.startsWith "unimplemented feature: " = true := by decide +kernel
    have failed (bus : Uart.Bus) (es : Events) :
        X86.Machine.step {s with external := bus, traceEventsRev := es} =
          some (.failed (.externalFailure UserFault.debugGap)
            (UserFault.debugCleared {resetStepFields s with external := bus, traceEventsRev := es})) :=
      step_debug_external (d.replay take bus es) (gap bus es)
    have g : UserGap e a := raw_gap h.slot.user.cpl h.slot.user.cs tag
      (failed s.external s.traceEventsRev)
    exact .inr (.inr ⟨g,.inl ⟨g,fun st m es _ _ =>
      ⟨_,_,failed ⟨m,st,[],[]⟩ (a.cpu.traceEventsRev ++ es),tag⟩⟩⟩)

end Kernel.Proofs.Direct.UserRun
