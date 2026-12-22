import Harness.Proofs.Controller.ResultCall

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
  {batch todo xs : List Harness.Item} {records : List Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing
variable {pipe : Harness.Pipe} {signals : List Signal} {stop mid : Stop σ}
  {entryPc returnPc' : Nat} {stream : Bytes} {outcome : Harness.Transfer}
  {caller copy other : X86.State σ}

open Parsing
variable {record : Harness.Record} {frame : Harness.Frame} {remaining : List Harness.Item}
variable {r : ReplyHead} {beg hst zst : X86.State σ} {first tailSignals : List Signal}

theorem checkResult (p : At img s 0x3b0 driveSP) (f : Program img ed)
    (h : Current root s n turn idx) (src : Resident s.external headerAddr r.bytes) :
    ∃ t, Compiled.Cursor dispatchCode s t (if acceptsResult r then 0x3ce else 0x3e4) ∧
      gpr t 4 = gpr s 4 ∧ Current root t n turn idx ∧
      gpr t 15 = word r.size ∧ gpr t 2 = 1 := by
  obtain ⟨tag,len⟩ := r.decode src
  obtain ⟨a,pa,ea⟩ := at3b0 (p.start f.writers.drive) (p.space.read _ _)
  have step := p.read pa (by rw [ea]; rfl)
  rw [len,widen32 r.small] at ea
  obtain ⟨b,pb,eb,fb⟩ := at3b7 pa (step.last.space.read _ _)
  obtain ⟨c,pc,ec,fc⟩ := at3be pb
  obtain ⟨u,pu,eu⟩ := at3c3 pc
  rw [fc,fb,pa.mem,tag,resultTag] at pu
  have cur := h.move (Scratch.still pu.mem) (by rw [eu,ec,eb,ea]; rfl)
    (by rw [eu,ec,eb,ea]; rfl) (by rw [eu,ec,eb,ea]; rfl) (by rw [eu,ec,eb,ea]; rfl)
  have sp : gpr u 4 = gpr s 4 := by rw [eu,ec,eb,ea]; rfl
  have size : gpr u 15 = word r.size := by rw [eu,ec,eb,ea]; rfl
  have value : gpr u 2 = 1 := by rw [eu,ec]; rfl
  by_cases ok : r.tag = 0x80 ∨ r.tag = 0x81
  · rw [decide_eq_true ok] at pu
    obtain ⟨v,pv,ev,fv⟩ := at3c5 pu
    obtain ⟨t,pt,et⟩ := at3cc pv
    rw [fv,dword,size,shrink32 r.small,natWord32 r.small] at pt
    have reg := et.trans ev
    have next := h.move (Scratch.still pt.mem) (by rw [reg,eu,ec,eb,ea]; rfl)
      (by rw [reg,eu,ec,eb,ea]; rfl) (by rw [reg,eu,ec,eb,ea]; rfl) (by rw [reg,eu,ec,eb,ea]; rfl)
    refine ⟨t,?_,by rw [reg,sp],next,by rw [reg,size],by rw [reg,value]⟩
    by_cases fit : r.size ≤ Harness.resultMax
    · rw [ite_eq_left (show acceptsResult r from ⟨ok,fit⟩)]
      rw [decide_eq_true (show r.size ≤ 0x4000 from fit)] at pt
      exact pt
    · rw [ite_eq_right (show ¬ acceptsResult r from fun h => fit h.2)]
      rw [decide_eq_false (show ¬ r.size ≤ 0x4000 from fit)] at pt
      exact pt
  · rw [decide_eq_false ok] at pu
    rw [ite_eq_right (show ¬ acceptsResult r from fun h => ok h.1)]
    exact ⟨u,pu,sp,cur,size,value⟩

end Dispatch

end JobChannel.Controller
