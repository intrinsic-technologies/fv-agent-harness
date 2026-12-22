import Harness.Proofs.Controller.ResultText
import Harness.Proofs.Controller.RecordProgress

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

variable [StackModel σ]

theorem invalidResultText (p : At img s 0x42b driveSP) (f : Driver img ed) (old : Saved s origin) :
    ∃ t, Exit img s t 1 := by
  obtain ⟨a,pa,ea⟩ := at42b (p.start f.writers.drive)
  obtain ⟨b,pb,eb⟩ := at430 pa
  obtain ⟨c,pc,ec,fc⟩ := at433 pb
  obtain ⟨y,py,ey⟩ := at436 pc
  rw [BitVec.xor_self] at eb
  have bad : cond c 5 = false := by rw [fc,octet,eb]; rfl
  rw [bad] at py
  have path := p.read py (by rw [ey,ec,eb,ea]; rfl)
  obtain ⟨t,last⟩ := exitRow (rc := 1) path.last f (old.move path.delta)
    (by rw [dword,ey,ec,eb,ea]; rfl) (by rw [octet,ey,ec,eb]; rfl)
  exact ⟨t,last.prepend path.route⟩

omit [StackModel σ] in
theorem toResultText (p : At img s 0x3e2 driveSP) (f : Program img ed)
    (ret : gpr s 0 = 0) (len : gpr s 15 = word data.length) (out : Output s false data) :
    ∃ a, At img a 0x417 driveSP ∧ CheckedTravel s a ∧ Scratch s a ∧ Fixed s a ∧
      gpr a 7 = resultAddr ∧ dword a 6 = word32 data.length ∧ Output a false data := by
  obtain ⟨b,pb,eb⟩ := at3e2 (p.start f.writers.drive)
  obtain ⟨c,pc,ec,fc⟩ := at3e4 pb
  obtain ⟨d,pd,ed'⟩ := at3e6 pc
  have ok : cond c 4 = true := by rw [fc,dword,eb,dword,ret]; rfl
  rw [ok] at pd
  obtain ⟨e,pe,ee⟩ := at40d pd
  obtain ⟨a,pa,ea⟩ := at414 pe
  have path := p.read pa (by rw [ea,ee,ed',ec,eb]; rfl)
  have fixed := (((((Fixed.refl s).write eb).same ec).same ed').write ee)
  have size := (fixed 15 (by decide)).trans len
  have small : data.length < 2^32 := Nat.lt_of_le_of_lt out.fit (by decide)
  refine ⟨a,path.last,path.route,.still pa.mem,fixed.write ea,by rw [ea,ee]; rfl,?_,
    out.move path.delta⟩
  rw [dword,ea,dword,size,shrink32 small]; exact low32 _

variable [Separate σ]

theorem finishResult (p : At img s 0x3e2 driveSP) (f : Program img ed)
    (text : utfCode.found img) (h : Current root s n turn idx) (old : Saved root origin)
    (ret : gpr s 0 = 0) (len : gpr s 15 = word data.length) (out : Output s false data)
    (call : Harness.Call) (tag : UInt8) :
    if Harness.text data then
      ∃ t, At img t 0x2da driveSP ∧ CheckedTravel s t ∧ Current root t n turn idx ∧
        ToRender t idx (.call call ⟨tag,data⟩)
    else ∃ t, Exit img s t 1 := by
  obtain ⟨a,pa,ra,ma,fa,ptr,size,oa⟩ := toResultText p f ret len out
  obtain ⟨b,pb,rb,mb,fb,ob,rc⟩ := validateResult pa f text ptr size oa
  obtain ⟨c,pc,ec,fc⟩ := at41c (pb.start f.writers.drive)
  obtain ⟨d,pd,ed',fd⟩ := at41e pc
  obtain ⟨t,pt,et⟩ := at425 pd
  have test : cond d 5 = Harness.text data := by
    rw [fd,fc,dword,rc]; cases Harness.text data <;> rfl
  rw [test] at pt
  have path := pb.read pt (by rw [et,ed',ec]; rfl)
  have keep := ((((fa.then fb).same ec).write ed').same et)
  have cur := h.keep ((ma.join mb).join (.still pt.mem)) keep
  have route := (ra.join rb).join path.route
  cases valid : Harness.text data with
  | true =>
    rw [valid] at path
    exact ⟨t,path.last,route,cur,cur.size,by rw [et,ed']; rfl,
      (keep 15 (by decide)).trans len,ob.move path.delta⟩
  | false =>
    rw [valid] at path
    obtain ⟨u,last⟩ := invalidResultText path.last f.toDriver (cur.memory.saved old)
    exact ⟨u,last.prepend route⟩

end Dispatch

end JobChannel.Controller
