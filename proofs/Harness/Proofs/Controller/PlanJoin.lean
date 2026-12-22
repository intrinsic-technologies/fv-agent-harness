import Harness.Proofs.Controller.PlanFirstCall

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

variable [Separate σ]

theorem joinLoop (p : At img s 0x207 driveSP) (f : Routines img ed)
    (h : First s n turn before) (limit : gpr s 13 = 3) (small : before < 2^32) (buf : Buffer s d) :
    ∃ t, Along img s t 0x220 driveSP ∧ Sizing t n turn before 0 ∧ Buffer t d := by
  obtain ⟨a,w⟩ := at207 (p.point.site f.drive)
    (by rw [h.bp,endLoc]; exact p.space.stack.write _ _)
  rw [h.bp,endLoc,dword,h.saved,shrink32 small] at w
  have prev := p.spill w
  obtain ⟨b,pb,eb⟩ := at20b (prev.last.start f.drive)
  obtain ⟨c,pc,ec⟩ := at212 pb
  rw [BitVec.xor_self] at ec
  obtain ⟨t,pt,et⟩ := at215 pc
  have path := prev.extend pt (by rw [et,ec,eb]; rfl)
  have batch := h.toBatch.move path.delta
    (by rw [et,ec,eb,w.regs]; rfl) (by rw [et,ec,eb,w.regs]; rfl)
  refine ⟨t,path,⟨batch,?_,small,?_,?_,?_⟩,unchanged (buf.later w.change (by decide) (by decide)) pt.mem⟩
  · rw [pt.mem]; exact Parsing.load w (by decide) (by decide)
  · rw [et,ec,eb,w.regs]; exact limit
  · rw [et,ec]; rfl
  · rw [et,ec,eb]; rfl

variable [StackModel σ]

theorem sizeAll (p : At img s 0x1df driveSP) (f : Routines img ed) (r : Constants s ed)
    (h : Batch s items.length turn) (rows : Pending s 0 items) (ptr : gpr s 14 = itemsAddr)
    (len : gpr s 15 = word d.length) (buf : Buffer s d) :
    ∃ t, Sized img s t items.length turn d.length d items := by
  cases items with
  | nil => exact ((by decide : ¬0 < (List.nil : List Harness.Item).length) h.size.1).elim
  | cons item xs =>
    obtain ⟨a,pa,q,arg,b⟩ := beginSizing p f h ptr len buf
    have data := moveRows rows pa.delta
    rw [Pending] at data
    obtain ⟨⟨pos,seen,head⟩,rest⟩ := data
    obtain ⟨c,raw,pc,q',limit,sz,post⟩ := sizeFirst pa.last f (r.move pa.delta) q arg head b
    have next := pc.last
    by_cases fit : d.length + item.reserve ≤ maxRequest
    · rw [firstPC,ite_eq_left fit] at next
      obtain ⟨u,pu,loop,b'⟩ := joinLoop next f q' limit (bufferSmall buf.size) (post fit)
      have piece := pc.join pu
      have prev := pa.join piece
      obtain ⟨t,res⟩ := sizeRows prev.last f (r.move prev.delta) loop b' (moveRows rest piece.delta)
        (by rw [List.length_cons]; omega)
      exact ⟨t,res.cons prev sz⟩
    · rw [firstPC,ite_eq_right fit] at next
      obtain ⟨t,pt,batch,stop⟩ := firstLimit next f q' limit
      exact ⟨t,tooLarge (pa.join (pc.join pt)) batch stop fit⟩

end Dispatch

end JobChannel.Controller
