import Harness.Proofs.Controller.BatchBound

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
variable {cnt turn before current num : Nat} {args extra prior history : Bytes}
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

variable [Separate σ] [StackModel σ] [UniqueCells σ]

theorem Trace.batch (trace : Trace last s q) (current : Synced q requests commands net results)
    (p : Progress img ed cfg origin s keys n turn idx d items)
    (f : Program img ed) (text : utfCode.found img) :
    BatchBound img ed cfg origin keys n turn d last requests commands net
      (Harness.serve items results) := by
  induction items generalizing s q commands results idx d with
  | nil =>
    have size := p.size
    rw [List.length_nil,Nat.add_zero] at size
    subst idx
    refine .inr ⟨[],results,s,q,rfl,?_,?_,trace⟩
    · rw [List.flatMap_nil,List.append_nil]; exact p
    · change Synced q requests (commands ++ []) net results
      rw [List.append_nil]; exact current
  | cons item items ih =>
    cases item with
    | message b =>
      obtain ⟨t,go,next⟩ := p.message f.writers
      rw [Harness.serve]
      apply BatchBound.push
      have eq : rowBytes (.message b) = [] := rfl
      rw [eq,List.append_nil]
      exact ih (trace.after go) current next
    | call c =>
      obtain ⟨_,_,row⟩ := p.first
      rcases trace.issue current p.atItem f p.context.saved p.index row with
        early | ⟨a,qa,start,qaOk,reads⟩
      · exact .cut early
      rcases reads.resultPipe qaOk start f text p.context.saved c with
        early | ⟨frame,rest,t,qt,parsed,good,qtOk,run,point,cur,args⟩
      · exact .cut early
      obtain ⟨u,go,next⟩ := Progress.append (record := .call c frame) p f.writers good
        point cur.memory cur.index args
      have valid : Harness.text frame.body = true := good.2
      rw [Harness.serve,parsed]
      dsimp only
      rw [ite_eq_left valid]
      apply BatchBound.push
      have eq : rowBytes (.call c frame) = c.frame.bytes := by
        change c.frame.bytes ++ [] = _
        rw [List.append_nil]
      rw [eq]
      exact ih (run.after go) qtOk next

end Dispatch

end JobChannel.Controller
