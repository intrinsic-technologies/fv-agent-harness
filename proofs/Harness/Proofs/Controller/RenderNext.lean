import Harness.Proofs.Controller.RenderRow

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

def advancePC (idx n : Nat) := if idx+1 < n then 0x2c0 else 0x40b

theorem afterRender (p : At img s 0x2ea driveSP) (f : Routines img ed)
    (q : Index s n turn idx) (success : gpr s 0 = 1) :
    ∃ t, Compiled.Cursor dispatchCode s t 0x3f5 ∧ gpr t 4 = gpr s 4 ∧
      Index t n turn idx ∧ octet t 15 = 1 := by
  obtain ⟨a,pa,ea,fa,_⟩ := at2ea (p.start f.drive)
  obtain ⟨b,pb,eb,_⟩ := at2ec pa
  obtain ⟨c,pc,ec⟩ := at2f0 pb
  obtain ⟨d,pd,ed⟩ := at2f5 pc
  obtain ⟨u,pu,eu⟩ := at2f9 pd
  obtain ⟨v,pv,ev,fv⟩ := at2fc pu
  obtain ⟨t,pt,et⟩ := at2ff pv
  have flag : octet u 15 = 1 := by
    rw [octet,eu,ed,ec,eb,fa,dword,success]
    change (mergeGPR 8 1 (gpr a 15)).setWidth 8 = 1
    rw [narrow]
  rw [fv,flag] at pt
  have next := q.move (Delta.still (hi := 0) pt.mem) (by rw [et,ev,eu,ed,ec,eb,ea]; rfl)
    (by rw [et,ev,eu,ed,ec,eb,ea]; rfl) (by rw [et,ev,eu,ed,ec,eb,ea]; rfl)
  exact ⟨t,pt,by rw [et,ev,eu,ed,ec,eb,ea]; rfl,next,by rw [octet,et,ev]; exact flag⟩

theorem advance (p : At img s 0x3f5 driveSP) (f : Routines img ed)
    (q : Index s n turn idx) (lt : idx < n) (flag : octet s 15 = 1) :
    ∃ t, Compiled.Cursor dispatchCode s t (advancePC idx n) ∧ gpr t 4 = gpr s 4 ∧
      Index t n turn (idx+1) ∧ octet t 15 = 1 := by
  obtain ⟨a,pa,ea⟩ := at3f5 (p.start f.drive)
  have first := p.read pa (by rw [ea]; rfl)
  obtain ⟨b,pb,eb⟩ := at3f8 pa (first.last.space.read _ _)
  rw [pa.mem,q.toBatch.value] at eb
  obtain ⟨c,pc,ec⟩ := at3ff pb
  obtain ⟨u,pu,eu,fu⟩ := at402 pc
  obtain ⟨t,pt,et⟩ := at405 pu
  have bound := q.size
  have inc : gpr c 14 = word (idx+1) := by rw [ec,eb,ea,q.atRow,successor]; rfl
  have count : gpr c 0 = word n := by rw [ec,eb]; rfl
  rw [fu,inc,count,natWord (by omega),natWord (by omega)] at pt
  have path : Compiled.Cursor dispatchCode s t (advancePC idx n) := by simpa only [advancePC,decide_eq_true_eq] using pt
  have batch := q.toBatch.move (Delta.still (hi := 0) pt.mem) (by rw [et,eu,ec,eb,ea]; rfl)
    (by rw [et,eu,ec,eb,ea]; rfl)
  exact ⟨t,path,by rw [et,eu,ec,eb,ea]; rfl,⟨batch,by rw [et,eu,inc]⟩,
    by rw [octet,et,eu,ec,eb,ea]; exact flag⟩

theorem renderNext (p : At img s 0x2ea driveSP) (f : Routines img ed)
    (q : Index s n turn idx) (lt : idx < n) (success : gpr s 0 = 1) :
    ∃ t, Along img s t (advancePC idx n) driveSP ∧ t.external = s.external ∧
      Index t n turn (idx+1) ∧ octet t 15 = 1 := by
  obtain ⟨u,pu,sp,qu,flag⟩ := afterRender p f q success
  have prev := p.read pu sp
  obtain ⟨t,pt,et,qt,end_⟩ := advance prev.last f qu lt flag
  exact ⟨t,prev.extend pt et,pt.mem.trans pu.mem,qt,end_⟩

end Dispatch

end JobChannel.Controller
