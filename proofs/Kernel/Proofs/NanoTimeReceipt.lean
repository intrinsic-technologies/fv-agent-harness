import Kernel.Proofs.NanoTimeEvent

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.Schedule (procTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {model b c : PlatformState} {u : Fin 16} {ip va id r : Addr}
variable {i j k h l q a : Nat} {m m' m'' : Ram}

inductive Receipt (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (j k q : Nat) (u : Fin 16) (m' : Ram) : Addr → Prop where
  | invalid : 1 < (regRdi (traceWith e sig model j).cpu).toNat →
      Frame (c6iMetalLayout.slotRange u).contains (traceWith e sig model j).cpu.external m' →
      Receipt e sig model j k q u m' 0xffffffffffffffea
  | fault : (regRdi (traceWith e sig model j).cpu).toNat ≤ 1 →
      ¬ Accepts (traceWith e sig model j).cpu.external u (regRsi (traceWith e sig model j).cpu) →
      Frame (c6iMetalLayout.slotRange u).contains (traceWith e sig model j).cpu.external m' →
      Receipt e sig model j k q u m' 0xfffffffffffffff2
  | ok {a : Nat} : (regRdi (traceWith e sig model j).cpu).toNat ≤ 1 →
      Accepts (traceWith e sig model j).cpu.external u (regRsi (traceWith e sig model j).cpu) →
      j+197 ≤ a → a+44 ≤ q → Event e sig model a →
      Timespec e k a u (regRdi (traceWith e sig model j).cpu)
        (regRsi (traceWith e sig model j).cpu) m' →
      Receipt e sig model j k q u m' 0

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
