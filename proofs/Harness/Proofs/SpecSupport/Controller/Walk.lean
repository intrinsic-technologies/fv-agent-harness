import Harness.Spec.Controller.Slot
import Harness.Spec.Agent.Confinement
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Harness.Spec.Controller

open X86 X86.Machine X86.Helpers X86.UserProcess
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Elf
open Kernel.Spec.Machine
open JobChannel
open JobChannel.Startup
open JobChannel.HTTPS.Agent
open JobChannel.HTTPS.Agent.Pipes (Tape Transfer Frames Changes Preserves record slot sent taken)
open scoped JobChannel.Startup.Virtual

structure Silent (r : KernelRun) (k n : Nat) (d : Harness.Pipe) : Prop where
  keep : Preserves (record r k n d) (slot r k n d) (slot r k (n + 1) d)
  record_eq : record r k (n + 1) d = record r k n d
  write_eq : Pipes.written r k n d = []
  read_eq : Pipes.read r k n d = []

abbrev TableBytes (L : LayoutConfig) : BitVec 64 → Prop := fun a => L.pageTables.contains a

end Harness.Spec.Controller
