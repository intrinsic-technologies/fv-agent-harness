import Harness.Proofs.Controller.ResultStop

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

variable [Separate σ] [StackModel σ] [UniqueCells σ]

theorem payloadOffer (p : At img s 0x3ce driveSP) (f : Program img ed)
    (h : Current root s n turn idx) (size : gpr s 15 = word data.length)
    (small : data.length < 2^32) :
    ∃ t a, Offer img s t a 0x3dd 0x3e2 .result resultAddr data ∧
      Current root t n turn idx ∧ gpr t 15 = word data.length := by
  obtain ⟨b,pb,eb⟩ := at3ce (p.start f.writers.drive)
  obtain ⟨c,pc,ec⟩ := at3d3 pb
  obtain ⟨t,pt,et⟩ := at3da pc
  have path := p.read pt (by rw [et,ec,eb]; rfl)
  have frame := path.last.frame 2
  obtain ⟨a,pa,go⟩ := invoke3dd f.writers.drive frame
  have route := path.route.join (CheckedTravel.step frame.rip go.checked)
  have kept := (((Fixed.refl s).write eb).write ec).write et
  refine ⟨t,a,⟨path.last,route,.still pt.mem,invoke f.transfer frame pa go (by decide)
    (by unfold TrapPc; decide) ?_ (by intro bad; contradiction)⟩,
    h.keep (.still pt.mem) kept,(kept 15 (by decide)).trans size⟩
  refine ⟨?_,?_,?_,small⟩
  · rw [dword,et,ec,eb]; rfl
  · rw [et,ec]; rfl
  · have len : gpr c 15 = word data.length := by rw [ec,eb]; exact size
    rw [dword,et,dword,len,shrink32 small]; exact low32 _

theorem resultPayload (p : At img s 0x3a7 driveSP) (f : Program img ed)
    (h : Current root s n turn idx) (old : Saved root origin) (ret : gpr s 0 = 0)
    (src : Resident s.external headerAddr r.bytes) (len : acceptsResult r → data.length = r.size) :
    if acceptsResult r then
      ∃ t a, Offer img s t a 0x3dd 0x3e2 .result resultAddr data ∧
        Current root t n turn idx ∧ gpr t 15 = word data.length
    else ∃ t, Exit img s t 1 := by
  obtain ⟨a,pa,sa,fixed,_⟩ := afterResultHeader p f false ret
  have first := p.read pa sa
  obtain ⟨b,pb,sb,cur,size,rc⟩ := checkResult (r := r) first.last f
    (h.keep (.still pa.mem) fixed) (by rw [pa.mem]; exact src)
  have path := first.extend pb sb
  by_cases good : acceptsResult r
  · rw [ite_eq_left good] at path ⊢
    obtain ⟨t,y,offer,post,count⟩ := payloadOffer (data := data) path.last f cur
      (by rw [len good,size]) (by rw [len good]; exact r.small)
    exact ⟨t,y,⟨offer.atCall,path.route.join offer.route,
      (Scratch.still (pb.mem.trans pa.mem)).join offer.memory,offer.inv⟩,post,count⟩
  · rw [ite_eq_right good] at path ⊢
    obtain ⟨t,exit⟩ := stopResult path.last f.toDriver (cur.memory.saved old) rc (.inl rfl)
    exact ⟨t,exit.prepend path.route⟩

end Dispatch

end JobChannel.Controller
