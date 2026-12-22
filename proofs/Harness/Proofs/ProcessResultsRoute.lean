import Harness.Proofs.ProcessToolsTrace
import Harness.Proofs.ToolsSharedExecution

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared

inductive Route : CPU → CPU → Prop
  | nil (s : CPU) : Route s s
  | cons {s t u : CPU} : ToolsTrace.Step s t → Route t u → Route s u

variable {s t u : CPU} {c : Region}

theorem Route.join (h : Route s t) (p : Route t u) : Route s u := by
  induction h with
  | nil => exact p
  | cons step _ ih => exact .cons step (ih p)

theorem Route.ofLocal (h : ToolsTrace.LocalPath c s t) : Route s t := by
  induction h with
  | nil => exact .nil _
  | cons _ step _ ih => exact .cons step ih

theorem Route.one (h : ToolsTrace.Step s t) : Route s t := .cons h (.nil _)

theorem Route.append (h : Route s t) (p : ToolsTrace.LocalPath c t u) :
    Route s u := h.join (.ofLocal p)

end JobChannel.HTTPS.Agent.ProcessResults
