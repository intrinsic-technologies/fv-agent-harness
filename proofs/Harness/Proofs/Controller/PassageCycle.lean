import Harness.Proofs.Controller.Passage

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
  {plan : Harness.Plan} {calls : List Harness.Call}
variable {r₀ r₁ r₂ : Ports} {f : Harness.Isolation.Flow} {rs more : List Signal}

theorem appendFlush (run : Outbox.Flush origin pipe f s rs w unused back c c')
    (ok : back = true) (more : List Signal) :
    Outbox.Flush origin pipe f s (rs ++ more) w (unused ++ more) back c c' := by
  induction run with
  | cpu user before step _ ih => exact .cpu user before step (ih ok)
  | ret pc => exact .ret pc
  | wait => contradiction
  | park pc _ ih => exact .park pc (ih ok)
  | reply pc kernel event _ ih => exact .reply pc kernel event (ih ok)

theorem appendPull (run : Inbox.Pull origin pipe f s rs w unused back c c')
    (ok : back = true) (more : List Signal) :
    Inbox.Pull origin pipe f s (rs ++ more) w (unused ++ more) back c c' := by
  induction run with
  | cpu user before step _ ih => exact .cpu user before step (ih ok)
  | ret pc => exact .ret pc
  | wait => contradiction
  | park pc _ ih => exact .park pc (ih ok)
  | reply pc kernel event _ ih => exact .reply pc kernel event (ih ok)

theorem Cycle.append (run : Cycle s q t q' true) (tail : List Signal) :
    Cycle s (q.load (q.schedule ++ tail)) t (q'.load (q'.schedule ++ tail)) true := by
  cases run with
  | request fd act => exact .request fd (appendFlush act rfl tail)
  | reply fd act => exact .reply fd (appendPull act rfl tail)
  | command fd act => exact .command fd (appendFlush act rfl tail)
  | result fd act => exact .result fd (appendPull act rfl tail)

theorem Reaches.cycle (pc : s.RIP = pcAt 0xb00)
    (e : Cycle s (q.load rs) t (q'.load []) true) : Reaches s q t q' :=
  ⟨rs,fun tail => .cycle pc (e.append tail)⟩

end Dispatch

end JobChannel.Controller
