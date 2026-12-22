import Harness.Proofs.ProcessToolsDispatch

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools ToolsArgs ToolsShared
open ToolsElf (dispatchCode dispatchFound)
open Harness.Spec.Headline

variable {s t a : CPU} {f : Frame} {m : Mem} {r : KernelRun} {k j i : Nat}

structure AtSetup (s : CPU) (f : Frame) : Prop where
  ready : ReadyToStep s
  ip : s.RIP = pcAt 0x18b4
  mem : Loaded s.external
  low : 0x103ef0408 ≤ (stackPtr s).toNat
  high : (stackPtr s).toNat ≤ 0x103ff0000
  tag : (dword s 7).toNat = f.tag.toNat
  len : (dword s 6).toNat = f.body.length
  size : f.body.length ≤ argsMax
  input : Resident s.external 0x10001c0d0 f.body

end JobChannel.HTTPS.Agent.ProcessTools
