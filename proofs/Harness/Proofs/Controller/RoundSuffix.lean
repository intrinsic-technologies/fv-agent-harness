import Harness.Proofs.Controller.NextRound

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
variable {w : X86.State σ} {unused : List Signal} {back : Bool}
  {c c' c₀ : Harness.Traffic.Channel} {sent input consumed rest : Bytes}
variable {q q' q₀ last : Ports} {net results requests replies commands outputs : Bytes}

instance : PureCode ed.address where
  span ip low high := .inl ⟨Nat.le_trans (by cases ed <;> dsimp only [Edition.address] <;> decide) low,
    Nat.lt_of_lt_of_le high (by cases ed <;> dsimp only [Edition.address] <;> decide)⟩

variable [Separate σ] [StackModel σ]

theorem Top.appendSuffix (p : Top img ed cfg origin s keys turn d)
    (f : Text img ed) :
    ∃ t, Along img s t 0xab driveSP ∧ Buffer t (d ++ cfg.last) ∧
      gpr t 14 = word (d ++ cfg.last).length ∧ gpr t 15 = word d.length ∧
      gpr t 5 = mainBP ∧ gpr t 3 = word turn := by
  obtain ⟨a,pa,ea⟩ := at88 (p.point.start f.before) p.buf.read
  rw [p.buf.used,widen32 (bufferSmall p.buf.size)] at ea
  have ha := p.point.read pa (by rw [ea]; rfl)
  obtain ⟨b,pb,eb⟩ := at8f (ha.last.start f.addr)
  have hb := ha.extend pb (by rw [eb]; rfl)
  obtain ⟨c,pc,ec⟩ := at96 (hb.last.start f.send)
  have hc := hb.extend pc (by rw [ec]; rfl)
  have prompt := (p.context.move hc.delta).prompt
  have input : Stable c ed.suffix cfg.last :=
    ⟨prompt.last,by cases ed <;> dsimp only [Edition.suffix] <;> decide,.inl prompt.below.2⟩
  have prev := unchanged p.buf (pc.mem.trans (pb.mem.trans pa.mem))
  obtain ⟨u,w⟩ := Writing.write (j := 0xa0) hc.last f.add (invoke9b f.send) prev
    (by rw [ec,eb]; rfl) (by rw [dword,ec,prompt.lastLen]; rfl)
    (by rw [prompt.lastLen]; decide) input.supply
  have hu := hc.join (hc.last.back w.toBack)
  have buf := w.ok p.room
  obtain ⟨t,_,pt,sp,et⟩ := readyToSend f.send (hu.last.frame 2) (w.yes p.room) buf
  refine ⟨t,hu.extend pt sp,unchanged buf pt.mem,by rw [et]; rfl,?_,?_,?_⟩
  · rw [et]; change gpr u 15 = _
    rw [w.regs 15 (by decide),ec,eb,ea]; rfl
  · rw [et]; change gpr u 5 = _
    rw [w.regs 5 (by decide),ec,eb,ea]; exact p.bp
  · rw [et]; change gpr u 3 = _
    rw [w.regs 3 (by decide),ec,eb,ea]; exact p.round

end Dispatch

end JobChannel.Controller
