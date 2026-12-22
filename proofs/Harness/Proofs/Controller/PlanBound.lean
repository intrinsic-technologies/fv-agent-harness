import Harness.Proofs.Controller.ControllerCode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Dispatch
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes}
variable {cnt turn before current num : Nat} {args extra prior : Bytes}
  {todo xs : List Harness.Item} {records : List Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing
variable {pipe : Harness.Pipe} {signals : List Signal} {stop mid : Stop σ}
  {entryPc returnPc' : Nat} {stream : Bytes} {outcome : Harness.Transfer}
  {caller copy other : X86.State σ}

open Parsing
variable {record : Harness.Record} {frame : Harness.Frame} {remaining : List Harness.Item}
variable {r : ReplyHead} {beg hst zst : X86.State σ} {first tailSignals : List Signal}
variable {w : X86.State σ} {unused : List Signal} {back : Bool}
  {c c' c₀ : Harness.Traffic.Channel} {sent input consumed rest : Bytes}
variable {q q' q₀ last : Ports} {net results requests replies commands outputs : Bytes}
variable {history additions : List Harness.Record} {fuel : Nat} {outputs₀ : List Harness.Output}
  {plan : Harness.Plan} {cmds : List Harness.Call}

def planned (p : Harness.Pipe) (os : List Harness.Output) :=
  Harness.stream (Harness.expected p os)

def PlanBound (q : Ports) (requests commands : Bytes) (plan : Harness.Plan) : Prop :=
  Bound q (requests ++ planned .request plan.writes) (commands ++ planned .command plan.writes)

section
omit [Bindings]

theorem plannedRequest (b : Bytes) (os : List Harness.Output) :
    planned .request (.request b :: os) = (Harness.Frame.request b).bytes ++ planned .request os ∧
    planned .command (.request b :: os) = planned .command os := by
  simp [planned,Harness.expected,Harness.Output.pipe,Harness.Output.frame,Harness.stream]

theorem plannedCalls (calls : List Harness.Call) (os : List Harness.Output) :
    planned .request (Harness.written calls ++ os) = planned .request os ∧
    planned .command (Harness.written calls ++ os) = commandBytes calls ++ planned .command os := by
  induction calls with
  | nil => simp [Harness.written,commandBytes]
  | cons c cs ih =>
    have first : planned .request (.command c :: (Harness.written cs ++ os)) =
        planned .request (Harness.written cs ++ os) := by
      simp [planned,Harness.expected,Harness.Output.pipe]
    have second : planned .command (.command c :: (Harness.written cs ++ os)) =
        c.frame.bytes ++ planned .command (Harness.written cs ++ os) := by
      simp [planned,Harness.expected,Harness.Output.pipe,Harness.Output.frame,Harness.stream]
    change planned .request (.command c :: (Harness.written cs ++ os)) = _ ∧
      planned .command (.command c :: (Harness.written cs ++ os)) = _
    rw [first,second,ih.1,ih.2]
    simp only [commandBytes,List.flatMap_cons,List.append_assoc,and_self]

theorem PlanBound.receipt (h : Bound q requests commands) (p : Harness.Plan) :
    PlanBound q requests commands p :=
  h.grow (List.prefix_append ..) (List.prefix_append ..)

theorem PlanBound.request (h : PlanBound q (requests ++ (Harness.Frame.request data).bytes)
    commands plan) :
    PlanBound q requests commands (plan.prepend [.request data]) := by
  unfold PlanBound
  rw [Harness.Plan.prepend,List.singleton_append,(plannedRequest ..).1,(plannedRequest ..).2,
    ← List.append_assoc]
  exact h

theorem PlanBound.calls (h : PlanBound q requests (commands ++ commandBytes cmds) plan) :
    PlanBound q requests commands (plan.prepend (Harness.written cmds)) := by
  unfold PlanBound
  rw [Harness.Plan.prepend,(plannedCalls ..).1,(plannedCalls ..).2,← List.append_assoc]
  exact h

theorem PlanBound.cut (h : Bound q requests (commands ++ commandBytes cmds)) (rc : Harness.Exit) :
    PlanBound q requests commands ⟨Harness.written cmds,rc⟩ := by
  have goal := (PlanBound.receipt h (Harness.halt rc)).calls
  simpa only [Harness.Plan.prepend,Harness.halt,List.append_nil] using goal

end

end Dispatch

end JobChannel.Controller
