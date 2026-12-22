import Harness.Proofs.WorkRead.BodySpec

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

open ProcessTools (OffGate)
open Harness.Spec.Headline

variable {s t u : CPU} {c : Region} {a : _root_.JobChannel.Harness.Tools.Action}

def Outside (c : Region) : Prop :=
  (pcAt c.base).toNat + c.bytes.length ≤ ToolIO.toolArgsReturnPC.toNat ∨
    ToolIO.dispatchPC.toNat < (pcAt c.base).toNat

theorem outsideEntry : Outside readEntryCode := .inr (by decide)
theorem outsideBody : Outside body1d87 := .inr (by decide)
theorem outsideTail : Outside body1e7f := .inr (by decide)
theorem outsidePut : Outside ToolsElf.putCode := .inl (by decide)
theorem outsideStr : Outside ToolsElf.strCode := .inl (by decide)

theorem Outside.off (h : Outside c) (mem : Binary.Member c s) : OffGate s := by
  have lt : ToolIO.toolArgsReturnPC.toNat < ToolIO.dispatchPC.toNat := by decide
  unfold Outside at h
  unfold Binary.Member at mem
  constructor <;> intro eq <;> rw [eq] at mem <;> omega

theorem Outside.path (h : Outside c) (p : ToolsTrace.LocalPath c s t) :
    ProcessTools.Path OffGate s t := by
  induction p with
  | nil => exact .nil _
  | cons mem step _ ih => exact .cons (h.off mem) step ih

theorem routeOfPath (p : ProcessTools.Path OffGate s t) : ProcessResults.Route s t := by
  induction p with
  | nil => exact .nil _
  | cons _ step _ ih => exact .cons step ih

theorem Segment.route (seg : Segment s t) : ProcessResults.Route s t := routeOfPath seg.path

end JobChannel.HTTPS.Agent.WorkRead
