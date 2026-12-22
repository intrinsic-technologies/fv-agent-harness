import Harness.Proofs.ProcessResultsLibrary
import Harness.Proofs.ProcessToolsCut

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults.Decimal
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness (literal)

def GuardedCall (pc : Nat) (digits : Word → Bytes) : Prop :=
  ∀ {s a : CPU} {xs : Bytes} {ret : Nat}, Accum s xs → ToolsShared.Room s →
    gpr s 7 = 0x10000c000 → ToolsTrace.Pushed s a pc (pcAt ret) →
    (pcAt ret).toNat < memoryLimit Mem →
    ∃ t, LibraryReturn s t ret (xs ++ digits (gpr s 6)) ∧
      ProcessTools.Path ProcessTools.OffGate a t

def GuardedSigned := GuardedCall 0x1330 (fun v => literal (toString v.toInt))
def GuardedUnsigned := GuardedCall 0x1270 (fun v => literal (toString v.toNat))

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
