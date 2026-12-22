import Harness.Proofs.Controller.CommandEnvelope
import Harness.Proofs.Controller.DispatchTable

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
  {batch todo xs : List Harness.Item} {records : List Harness.Record} {entry : Harness.Record}
  {k1 k2 : List Bytes} {rc : Word}

open Writing
variable {pipe : Harness.Pipe} {signals : List Signal} {stop mid : Stop σ}
  {entryPc returnPc' : Nat} {stream : Bytes} {outcome : Harness.Transfer}
  {caller copy other : X86.State σ}

open Parsing

structure CommandAt (s : X86.State σ) (idx pos seen : Nat) (call : Harness.Call) : Prop where
  row : Entry s idx pos seen (.call call)
  offset : memLoad s.external savedNext 64 = word (atBody pos (.call call))
  length : gpr s 15 = word call.args.length
  size : gpr s 12 = word (16*idx)

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem CommandAt.bound (h : CommandAt s idx pos seen call) :
    atBody pos (.call call) + call.args.length ≤ replyMax := h.row.record.fits

omit [Bindings] in
theorem tagByte (c : Harness.Call) :
    ((word32 (kind (.call c)).toNat).setWidth 64).setWidth 8 = c.tool.tag.toBitVec := by
  have all : ∀ t : Harness.Tool,
      ((word32 t.tag.toNat).setWidth 64).setWidth 8 = t.tag.toBitVec := by intro t; cases t <;> decide
  exact all _

variable [Separate σ]

theorem commandFields (p : At img s 0x310 driveSP) (f : Routines img ed)
    (q : Index s n turn idx) (h : Entry s idx pos seen (.call call))
    (choose : Chosen s idx (.call call)) :
    ∃ t, At img t 0x31e driveSP ∧ CheckedTravel s t ∧ Scratch s t ∧ Index t n turn idx ∧
      CommandAt t idx pos seen call ∧ octet t 0 = call.tool.tag.toBitVec := by
  have fit : atBody pos (.call call) + call.args.length ≤ replyMax := h.record.fits
  have addr : gpr s 12 + (gpr s 1 <<< 0) + 8 = field idx 8 := by
    rw [choose.size,choose.base]; exact rowField idx 8
  obtain ⟨a,pa,ea⟩ := at310 (p.start f.drive)
    (by rw [addr]; exact (InData.field h.limit).read p.space)
  rw [addr,h.record.window.offset,widen32 (sizeLimit (by omega))] at ea
  have prev := p.read pa (by rw [ea]; rfl)
  have bp : gpr a 5 = mainBP := by rw [ea]; exact q.bp
  have offset : gpr a 2 = word (atBody pos (.call call)) := by rw [ea]; rfl
  obtain ⟨b,w⟩ := at315 pa.toSite (by rw [bp,nextLoc]; exact prev.last.space.stack.write _ _)
  rw [bp,nextLoc,offset] at w
  have path := prev.join (prev.last.spill w)
  have row := h.move path.delta
  have base : gpr b 12 + (gpr b 1 <<< 0) + 12 = field idx 12 := by
    have r12 : gpr b 12 = word (16*idx) := by rw [w.regs,ea]; exact choose.size
    have r1 : gpr b 1 = itemsAddr := by rw [w.regs,ea]; exact choose.base
    rw [r12,r1]; exact rowField idx 12
  obtain ⟨t,pt,et⟩ := at319 (path.last.start f.drive)
    (by rw [base]; exact (InData.field h.limit).read path.last.space)
  rw [base,row.record.window.length,content,widen32 (sizeLimit (by omega))] at et
  have all := path.extend pt (by rw [et]; rfl)
  have m := ((Scratch.still pa.mem).join (.stack w.change)).join (.still pt.mem)
  have index := m.index q (by rw [et,w.regs,ea]; rfl) (by rw [et,w.regs,ea]; rfl)
    (by rw [et,w.regs,ea]; rfl)
  refine ⟨t,all.last,all.route,m,index,⟨m.entry h,?_,?_,?_⟩,?_⟩
  · rw [pt.mem]; exact load w (by decide) (by decide)
  · rw [et]; rfl
  · rw [et,w.regs,ea]; exact choose.size
  · have val : gpr t 0 = (word32 (kind (.call call)).toNat).setWidth 64 := by
      rw [et,w.regs,ea]; exact choose.tag
    rw [octet,val,tagByte]

end Dispatch

end JobChannel.Controller
