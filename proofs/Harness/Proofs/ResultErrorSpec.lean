import Harness.Proofs.ProcessResultsLibrary
import Harness.Proofs.ProcessResultsMessages

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open _root_.JobChannel.Harness (literal)
open Harness.Spec.Headline

def errorFootprint (s : CPU) (i : Nat) : Prop :=
  Spills s 32 i ∨ SpanAt replyBufferAddr 16384 i ∨ resetFields i

structure ErrorReturn (s t : CPU) (ret : Nat) (out : Bytes) : Prop where
  route : Route s t
  ready : ReadyToStep t
  rip : t.RIP = pcAt ret
  buf : Assembled t out
  frame : Changed s.external t.external (errorFootprint s)
  keep : Keep s t [0,1,2,6,7,8,9,10,11]

def ErrorCall : Prop :=
  ∀ {s a : CPU} {ret : Nat} {xs path : Bytes} {name : String} {v : Word},
    ToolsTrace.Pushed s a 0x2270 (pcAt ret) →
    (pcAt ret).toNat < memoryLimit Mem →
    ToolsShared.Room s → 0x103ef0120 ≤ (stackPtr s).toNat →
    Accum s xs →
    Message (gpr s 7) (literal name) → gpr s 6 = v →
    ToolsArgs.CStringAt s 0x10002c0d0 path → path.length ≤ 299 →
    ∃ t, ErrorReturn s t ret (xs ++ ResultIO.failure name path v.toInt)

end JobChannel.HTTPS.Agent.ProcessResults
