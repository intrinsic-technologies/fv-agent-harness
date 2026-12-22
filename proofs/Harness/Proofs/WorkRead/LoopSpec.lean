import Harness.Proofs.WorkRead.ServiceSpec
import Harness.Proofs.ProcessResultsCommand

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.WorkRead
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1d87 body1d87Found body1e7f body1e7fFound)
open ToolsElf (readEntryCode)

open _root_.JobChannel.Harness
open Harness.Spec.Headline
open ProcessResults (Request Entry PartialReply Resume StackRoom inputArray)
open Controller (word)

structure Context (a : Tools.Action) (s : CPU) : Prop where
  prepared : ∃ f, Tools.prepare f = some a
  first : Resident s.external 0x10002c0d0 (ToolsArgs.outputs a).first
  low : 0x103ef0408 ≤ (stackPtr s).toNat
  space : StackRoom s
  bp : gpr s 5 = stackPtr s + 0xc0

structure AtOpen (a : Tools.Action) (s : CPU) : Prop where
  request : Request s 0x1d9a
  ctx : Context a s
  buf : PartialReply s []
  nr : gpr s 0 = 4
  path : gpr s 7 = 0x10002c0d0
  flags : gpr s 6 = 0
  mode : gpr s 2 = 0
  status : gpr s 15 = 0

structure AtRead (a : Tools.Action) (s : CPU) : Prop where
  request : Request s 0x1e07
  ctx : Context a s
  nr : gpr s 0 = 0
  fd : gpr s 7 = 2
  dest : gpr s 6 = inputArray
  size : gpr s 2 = 8192
  buf : ∃ xs, PartialReply s xs ∧ xs.length ≤ 16320 ∧ gpr s 8 = word xs.length
  ptr : gpr s 12 = inputArray
  saved : gpr s 14 = 2

structure AtClose (a : Tools.Action) (s : CPU) (pc : Nat) : Prop where
  request : Request s pc
  ctx : Context a s
  nr : gpr s 0 = 5
  fd : gpr s 7 = 2
  buf : ∃ xs, PartialReply s xs ∧
    ((pc = 0x1dc8 ∧ (gpr s 13).toInt < 0) ∨
     (pc = 0x1ee8 ∧ (xs = [] ↔ gpr s 8 = 0)))

end JobChannel.HTTPS.Agent.WorkRead
