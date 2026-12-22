import Harness.Proofs.Controller.RecordStart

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

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes} {l : Label}

open _root_.JobChannel.Harness

def completed (out : Bytes) : Item → Record
  | .message b => .message b
  | .call c => .call c ⟨0x80,out⟩

def ResultBytes (mode : Bool) (item : Item) (out raw : Bytes) : Prop :=
  if mode then raw.length = item.reserve else raw = (completed out item).json

omit [Bindings] in
theorem messageBytes : ResultBytes mode (.message body) out (Record.message body).json := by
  cases mode <;> rfl

omit [Bindings] in
theorem functionBytes (valid : call.valid = true) (h : Gap mode out gap) :
    ResultBytes mode (.call call) out (rendered call gap) := by
  cases mode
  · have eq : gap = escape out := h
    rw [eq]
    exact callJson valid ⟨0x80,out⟩
  · exact callSize valid h

variable [StackModel σ] [Separate σ]

theorem recordBody (p : At img s 0x84e recordSP) (f : Routines img ed)
    (r : Constants s ed) (buf : Buffer s d) (h : Entry s idx pos seen item)
    (arg : gpr s 7 = Parsing.field idx 0) (bp : gpr s 5 = recordBP)
    (flag : dword s 6 = reserveFlag mode) (output : Output s mode out)
    (len : dword s 2 = word32 out.length)
    (old : Upper s (recordSP+8) (savedMain origin [pcAt j]))
    (low : (pcAt j).toNat < 0x100100000) :
    ∃ t raw, ResultBytes mode item out raw ∧ Done img origin s t j d raw := by
  obtain ⟨a,pa,row,sp,bp',mode',len'⟩ := selectRow p f h arg
  have prev := p.read pa sp
  have keep := old.move prev.delta.change (by decide)
  have m := prev.delta.widen (hi := driveSP.toNat) (by decide)
  cases item with
  | message b =>
    obtain ⟨t,pt⟩ := finishMessage prev.last f (r.move prev.delta) (unchanged buf pa.mem) row keep low
    exact ⟨t,_,messageBytes,pt.before prev.route m⟩
  | call c =>
    have key := (h.move prev.delta).key c rfl
    obtain ⟨t,gap,sz,q⟩ := finishCall prev.last f (r.move prev.delta) (unchanged buf pa.mem)
      row key (bp'.trans bp) (by rw [dword,mode']; exact flag) (output.move prev.delta)
      (by rw [dword,len']; exact len) keep low
    exact ⟨t,_,functionBytes h.valid sz,q.before prev.route m⟩

end Writing

end JobChannel.Controller
