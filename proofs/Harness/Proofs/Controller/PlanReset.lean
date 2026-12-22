import Harness.Proofs.Controller.PlanSuffix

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

theorem startDispatch (p : At img s 0x2ab driveSP) (f : Routines img ed)
    (h : Batch s n turn) (buf : Buffer s d) :
    ∃ t, Along img s t 0x2c0 driveSP ∧ Batch t n turn ∧ gpr t 14 = 0 ∧ Buffer t d := by
  obtain ⟨a,pa,ea,fa⟩ := at2ab (p.start f.drive) (p.space.read _ _)
  obtain ⟨b,pb,eb⟩ := at2b2 pa
  rw [fa,h.nz] at pb
  obtain ⟨c,pc,ec⟩ := at2b8 pb
  rw [BitVec.xor_self] at ec
  obtain ⟨t,pt,et⟩ := at2bb pc
  have path := p.read pt (by rw [et,ec,eb,ea]; rfl)
  have batch := h.move path.delta (by rw [et,ec,eb,ea]; rfl) (by rw [et,ec,eb,ea]; rfl)
  exact ⟨t,path,batch,by rw [et,ec]; rfl,unchanged buf pt.mem⟩

variable [Separate σ]

theorem reset (p : At img s 0x2a4 driveSP) (f : Routines img ed)
    (h : Batch s n turn) (buf : Buffer s (d ++ raw)) (size : gpr s 15 = word d.length) :
    ∃ t, Along img s t 0x2c0 driveSP ∧ Batch t n turn ∧ gpr t 14 = 0 ∧ Buffer t d := by
  obtain ⟨a,pa,ea,b⟩ := rewind p f buf size
  obtain ⟨t,pt,k,z,ok⟩ :=
    startDispatch pa.last f (h.keep pa.delta ((Fixed.refl s).same ea)) b
  exact ⟨t,pa.join pt,k,z,ok⟩

end Dispatch

end JobChannel.Controller
