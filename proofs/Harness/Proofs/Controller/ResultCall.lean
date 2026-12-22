import Harness.Proofs.Controller.ResultTag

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

structure Current (s t : X86.State σ) (n turn idx : Nat) : Prop where
  memory : Scratch s t
  index : Index t n turn idx
  size : gpr t 12 = word (16*idx)

theorem Current.move (h : Current s t n turn idx) (m : Scratch t u)
    (bp : gpr u 5 = gpr t 5) (round : gpr u 3 = gpr t 3)
    (next : gpr u 14 = gpr t 14) (size : gpr u 12 = gpr t 12) :
    Current s u n turn idx :=
  ⟨h.memory.join m,m.index h.index bp round next,size.trans h.size⟩

theorem Current.keep (h : Current s t n turn idx) (m : Scratch t u) (fixed : Fixed t u) :
    Current s u n turn idx :=
  ⟨h.memory.join m,m.fixed h.index fixed,(fixed 12 (by decide)).trans h.size⟩

theorem Current.resume (h : Current s t n turn idx) (ret : Resumed img t u j v) :
    Current s u n turn idx := h.keep ret.scratch ret.kept

variable [StackModel σ] [Separate σ] [UniqueCells σ]

theorem resultOffer (p : ReadStart img s t n turn idx) (f : Program img ed) (r : ReplyHead) :
    ∃ u a, Offer img t u a 0x3a2 0x3a7 .result headerAddr r.bytes ∧
      Current s u n turn idx := by
  obtain ⟨b,pb,eb⟩ := at391 (p.point.start f.writers.drive)
  obtain ⟨c,pc,ec⟩ := at396 pb
  obtain ⟨u,pu,eu⟩ := at39d pc
  have path := p.point.read pu (by rw [eu,ec,eb]; rfl)
  have frame := path.last.frame 2
  obtain ⟨a,pa,go⟩ := invoke3a2 f.writers.drive frame
  have route := path.route.join (CheckedTravel.step frame.rip go.checked)
  have base : Current s t n turn idx := ⟨p.memory,p.index,p.size⟩
  have kept := (((Fixed.refl t).write eb).write ec).write eu
  refine ⟨u,a,⟨path.last,route,.still pu.mem,invoke f.transfer frame pa go (by decide)
    (by unfold TrapPc; decide) ?_ (by intro h; contradiction)⟩,base.keep (.still pu.mem) kept⟩
  refine ⟨?_,?_,?_,by rw [r.length]; decide⟩
  · rw [dword,eu,ec,eb]; rfl
  · rw [eu,ec]; rfl
  · rw [dword,eu]; rfl

end Dispatch

end JobChannel.Controller
