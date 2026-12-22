import Harness.Proofs.Controller.RecordOutput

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

variable [StackModel σ]

theorem check9b4 : Check σ (recordCode ed) 0x9b4 0x9c9 0x9da := by
  intro s h
  obtain ⟨a,pa,ea⟩ := at9b4 (Compiled.start h)
  obtain ⟨t,pt,et⟩ := check9c5 pa.toSite
  rw [dword,ea] at pt
  exact ⟨t,pa.join pt,et.trans ea⟩

variable [Separate σ]

theorem reserveResult (p : At img s 0x9a8 recordSP) (f : Routines img ed)
    (buf : Buffer s d) :
    ∃ t gap, Gap true out gap ∧ Checked img s t recordSP 0x9c9 0x9da d gap := by
  obtain ⟨a,pa,ea⟩ := at9a8 (p.start f.record)
  rw [BitVec.xor_self] at ea
  obtain ⟨b,pb,eb⟩ := at9aa pa
  have prev := p.read pb (by rw [eb,ea]; rfl)
  have zero : gpr b 7 = 0 := by rw [eb,ea]; rfl
  have len : dword b 6 = word32 (6 * Harness.resultMax) := by rw [dword,eb]; rfl
  obtain ⟨z,gap,sz,w⟩ := makeRoom (j := 0x9b4) prev.last f.append (invoke9af f.record)
    (unchanged buf pb.mem) zero len (by decide)
  obtain ⟨t,pt⟩ := w.test prev.last f.record check9b4
  exact ⟨t,gap,sz,pt.before prev (((Fixed.refl s).write ea).write eb)⟩

end Writing

end JobChannel.Controller
