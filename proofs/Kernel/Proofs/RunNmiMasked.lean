import Kernel.Proofs.UserRunSource

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {start b c d : PlatformState} {k : Nat} {i : Fin 16} {v : Fin 256}
variable {I : Invariant} {x : View} {f ip sp : Addr} {o : StepObs}

structure MaskedArrival (i : Fin 16) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (c : PlatformState) (v : Fin 256) : Prop where
  raised : UserRun.Source i (raiseSignal (sig k) c)
  event : (input e (raiseSignal (sig k) c)).Current_Event = .Interrupt_Event
  vector : (input e (raiseSignal (sig k) c)).Interrupt_Vector = Int.ofNat v.val
  pc : (input e (raiseSignal (sig k) c)).RIP = c.cpu.RIP
  regs : (input e (raiseSignal (sig k) c)).GPR = c.cpu.GPR
  root : (input e (raiseSignal (sig k) c)).CR3 = c.cpu.CR3

namespace MaskedArrival
variable (h : MaskedArrival i e sig k c v)
include h

omit [Kernel.Proofs.NetworkConfig] in
theorem noPending : ¬ Resume.Pending (raiseSignal (sig k) c) := by
  intro pending
  have bad := h.event.symm.trans pending
  contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem clear : ¬ UserRun.TakeNmi (input e (raiseSignal (sig k) c)) :=
  fun take => h.noPending take.event

omit [Kernel.Proofs.NetworkConfig] in
theorem replay (bus : Uart.Bus) (es : List (String × String)) :
    let a := raiseSignal (sig k) c
    letI : Bindings := bindAt e a
    UserRun.Deferred {input e a with external := bus,traceEventsRev := es} := by
  letI : Bindings := bindAt e (raiseSignal (sig k) c)
  exact (h.raised.dispatch e).replay h.clear bus es

end MaskedArrival

end Kernel.Proofs.Direct.RunNmi
