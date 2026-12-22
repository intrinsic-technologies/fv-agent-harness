import Harness.Proofs.Controller.BatchState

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

variable [Separate σ] [StackModel σ]

theorem Progress.append (p : Progress img ed cfg origin s keys n turn idx d (record.item :: items))
    (f : Routines img ed) (good : record.good)
    (start : At img t 0x2da driveSP) (mem : Scratch s t) (q : Index t n turn idx)
    (args : ToRender t idx record) :
    ∃ u, CheckedTravel t u ∧
      Progress img ed cfg origin u keys n turn (idx+1) (d ++ record.json) items := by
  obtain ⟨bound,room⟩ := roomNext p.room good
  obtain ⟨pos,seen,row⟩ := p.first
  have ctx := mem.context p.context
  obtain ⟨v,before,qv,buf,val⟩ := render start f ctx.constants q (mem.entry row) args
    (mem.buf p.transcript) good bound
  obtain ⟨u,after,sm,qu,flag⟩ := renderNext before.last f qv p.lt val
  rw [loopAfter p.size] at after
  have all := before.join after
  have rows := mem.pending p.pending
  rw [Pending] at rows
  exact ⟨u,all.route,all.last,fun _ => flag,ctx.move all.delta,qu,
    by rw [← p.size,List.length_cons]; omega,moveRows rows.2 all.delta,unchanged buf sm,room⟩

theorem Progress.message (p : Progress img ed cfg origin s keys n turn idx d (.message body :: items))
    (f : Routines img ed) :
    ∃ u, CheckedTravel s u ∧ Progress img ed cfg origin u keys n turn (idx+1)
      (d ++ (Harness.Record.message body).json) items := by
  obtain ⟨_,_,row⟩ := p.first
  obtain ⟨t,pt,sp,qt,choose⟩ := chooseRow p.atItem f p.index row
  have path := p.atItem.read pt sp
  have args : ToRender t idx (.message body) :=
    ⟨choose.size,choose.base,choose.init,⟨Nat.zero_le _,fun _ => Resident.nil⟩⟩
  obtain ⟨u,route,post⟩ := Progress.append (record := .message body) p f trivial path.last
    (.still pt.mem) qt args
  exact ⟨u,path.route.join route,post⟩

end Dispatch

end JobChannel.Controller
