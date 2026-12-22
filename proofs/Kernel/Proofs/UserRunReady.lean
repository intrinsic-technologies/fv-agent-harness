import Kernel.Proofs.UserRunSource
import Kernel.Proofs.UserAccessOrdinary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure Ready (i : Fin 16) (c : PlatformState) : Prop extends Source i c where
  data : UserAccess.OrdinaryData c.cpu
  stack : UserAccess.Ordinary c.cpu.SS
  flatStack : c.cpu.SS.is_64bit_mode_data_segment = some false
  nonCode : c.cpu.SS.is_code = some false

variable {i : Fin 16} {c : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem Ready.raise (h : Ready i c) (x : Option AsyncSignal) : Ready i (raiseSignal x c) := by
  have src := h.toSource.raise x
  rcases x with _ | (_ | _) <;>
    exact ⟨src,h.data.transfer rfl rfl rfl rfl,h.stack,h.flatStack,h.nonCode⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Ready.fetchData (h : Ready i c) (e : PlatformEnv) :
    UserAccess.OrdinaryData (fetchInput (input e c)) :=
  h.data.transfer rfl rfl rfl rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Ready.fetchStack (h : Ready i c) (e : PlatformEnv) :
    UserAccess.Ordinary (fetchInput (input e c)).SS := h.stack

end Kernel.Proofs.Direct.UserRun
