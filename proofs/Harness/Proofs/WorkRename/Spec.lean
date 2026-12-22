import Harness.Proofs.ProcessWorkspaceSpec
import Harness.Proofs.ProcessToolsSample
import Harness.Proofs.ProcessToolsLength
import Harness.Proofs.ToolsEffectsOps

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.WorkRename
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ToolsArgs ToolsElf
open Kernel.Spec.Guarantees.ProcessView (BytesAt)

def SampleBuffer : Prop :=
  ∀ {r : KernelRun} {j : Nat} {p : Fin 16} {s : CPU} {a : Word} {bs : Bytes},
    ProcessTools.Sample r j p s → Area a bs.length →
      (Resident s.external a bs ↔ BytesAt (r.state j) p a.toNat bs)

structure Trap (s t : CPU) : Prop where
  path : ∃ b a, ToolsTrace.Cursor ToolsEffects.body19ce s b 0x19e1 ∧
    ToolsTrace.Pushed b a 0x2250 (pcAt 0x19e6) ∧
    LibAt wrapperCode a t 0x225d (libSpill a)
  ready : ReadyToStep t
  ip : t.RIP = pcAt 0x225d
  nr : gpr t 0 = 15
  src : gpr t 7 = 0x10002c0d0
  dst : gpr t 6 = 0x100040220
  frame : Changed s.external t.external (Spills s 2)
  sp : stackPtr t = stackPtr s - 8 - 8
  saved : memLoad t.external (stackPtr t) 64 = gpr s 5
  ret : memLoad t.external (stackPtr t + 8) 64 = pcAt 0x19e6

def CompiledRename : Prop :=
  ∀ {s : CPU}, ReadyToStep s → s.RIP = pcAt 0x19ce → Loaded s.external →
    0x103ef0408 ≤ (stackPtr s).toNat → (stackPtr s).toNat ≤ 0x103ff0000 →
    ∃ t, Trap s t

abbrev Rename (r : KernelRun) (k n : Nat) : Prop :=
  Harness.Proofs.ProcessWorkspace.Command r k n .rename

end JobChannel.HTTPS.Agent.WorkRename
