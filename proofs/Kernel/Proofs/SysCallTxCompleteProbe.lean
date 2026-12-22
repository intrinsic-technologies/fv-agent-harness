import Kernel.Proofs.NetRunTestLive
import Kernel.Proofs.FsSyscallAvoidFollow
import Kernel.Proofs.HighCertKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b : PlatformState} {pc : Addr} {op : Form} {q : Addr}

def TxP (q : Addr) : Prop :=
  Kernel.Proofs.Registry.roleBytes q ∨
    (Inputs q ∧ ¬ Window 0x123fec8 0x50 q ∧ ¬ Window 0x62a9e4 2 q)

omit [Kernel.Proofs.NetworkConfig] in
theorem TxP.input (h : TxP q) : Inputs q := by
  rcases h with role | ⟨inp,_,_⟩
  · exact Kernel.Proofs.Registry.PC.Journal.kept_input (.inl role)
  · exact inp

omit [Kernel.Proofs.NetworkConfig] in
theorem TxP.scratch (h : TxP q) : ¬ Window 0x123fec8 0x50 q := by
  rcases h with role | ⟨_,away,_⟩
  · have := Kernel.Proofs.Registry.role_below role
    unfold Window
    omega
  · exact away

omit [Kernel.Proofs.NetworkConfig] in
theorem TxP.head (h : TxP q) : ¬ Window 0x62a9e4 2 q := by
  rcases h with role | ⟨_,_,away⟩
  · have := Kernel.Proofs.Registry.role_below role
    unfold Window
    omega
  · exact away

omit [Kernel.Proofs.NetworkConfig] in
theorem TxP.roles (h : ProcessRun.RoleBytes q) : TxP q := .inl h

def TxTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Kernel.Proofs.Registry.PC.Avoid.Step TxP w e sig k a c o ∨
    HighCert.KernelPauseStep w e sig k a c o ∨ ∃ pc op, Sampled w e sig pc op k a c o

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
