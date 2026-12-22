import Harness.Proofs.Controller.ToolPipe
import Harness.Proofs.Controller.DispatchBackSites
import Harness.Proofs.Controller.DispatchNextSites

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

def resultBody : Harness.Record → Bytes
  | .message _ => []
  | .call _ r => r.body

omit [Bindings] in
theorem canonical (record : Harness.Record) :
    (completed (resultBody record) record.item).json = record.json := by cases record <;> rfl

structure ToRender (s : X86.State σ) (idx : Nat) (record : Harness.Record) : Prop where
  size : gpr s 12 = word (16*idx)
  base : gpr s 1 = itemsAddr
  count : gpr s 15 = word (resultBody record).length
  bytes : Output s false (resultBody record)

omit [Bindings] in
theorem renderPtr (i : Nat) : word (16*i) + itemsAddr = field i 0 := by
  have e := rowZero i
  rw [BitVec.shiftLeft_zero,plus_zero] at e
  exact e

variable [StackModel σ] [Separate σ]

theorem render (p : At img s 0x2da driveSP) (f : Routines img ed) (r : Constants s ed)
    (q : Index s n turn idx) (h : Entry s idx pos seen record.item)
    (args : ToRender s idx record) (buf : Buffer s d) (good : record.good)
    (fit : d.length + record.item.reserve ≤ maxRequest) :
    ∃ t, Along img s t 0x2ea driveSP ∧ Index t n turn idx ∧
      Buffer t (d ++ record.json) ∧ gpr t 0 = 1 := by
  obtain ⟨a,pa,ea⟩ := at2da (p.start f.drive)
  obtain ⟨b,pb,eb⟩ := at2dd pa
  obtain ⟨c,pc,ec⟩ := at2e0 pb
  obtain ⟨u,pu,eu⟩ := at2e2 pc
  rw [args.size,args.base,renderPtr] at ea
  rw [BitVec.xor_self] at ec
  have path := p.read pu (by rw [eu,ec,eb,ea]; rfl)
  have ptr : gpr u 7 = field idx 0 := by rw [eu,ec,eb,ea]; rfl
  have count : gpr c 15 = word (resultBody record).length := by rw [ec,eb,ea]; exact args.count
  have small : (resultBody record).length < 2^32 := Nat.lt_of_le_of_lt args.bytes.fit (by decide)
  obtain ⟨t,raw,info,w⟩ := writeRecord (j := 0x2ea) path.last f (r.move path.delta)
    (invoke2e5 f.drive) (unchanged buf pu.mem) (h.move path.delta) ptr
    (by rw [dword,eu,ec]; rfl) (args.bytes.move path.delta)
    (by rw [dword,eu,dword,count,shrink32 small]; exact low32 _)
  have eq : raw = record.json := Eq.trans (show raw = _ from info) (canonical record)
  rw [eq] at w
  have exactFit : d.length + record.json.length ≤ maxRequest :=
    Nat.le_trans (Nat.add_le_add_left (Harness.Record.within good) _) fit
  have eqs := path.join (path.last.back w.toBack)
  have next := q.move path.delta (by rw [eu,ec,eb,ea]; rfl) (by rw [eu,ec,eb,ea]; rfl)
    (by rw [eu,ec,eb,ea]; rfl)
  exact ⟨t,eqs,next.keep (path.last.back w.toBack).delta w.regs,w.ok exactFit,w.yes exactFit⟩

end Dispatch

end JobChannel.Controller
