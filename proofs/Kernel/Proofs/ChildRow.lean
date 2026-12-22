import Kernel.Proofs.ProcessRingsEdge

set_option autoImplicit false
namespace Kernel.Proofs.Direct.ChildRow
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution

def base (p : Fin 16) := Transport.pipeAddr KernelLinkMap.pinned p.val

def word (s : TraceStates) (p : Fin 16) (t d : Nat) : Nat :=
  (ramReadU32 (s t).cpu.external (base p + BitVec.ofNat 64 d)).toNat

def cell (s : TraceStates) (p : Fin 16) (t i : Nat) : UInt8 :=
  ramReadByte (s t).cpu.external (base p + BitVec.ofNat 64 (24+i))

def Live (s : TraceStates) (p : Fin 16) (start stop : Nat) : Prop :=
  ∀ t, start ≤ t → t ≤ stop → word s p t 0 = 1

end Kernel.Proofs.Direct.ChildRow
