import Harness.Proofs.Controller.RecordPiece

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

variable [Separate σ] [StackModel σ]

theorem put863 (f : Routines img ed) :
    Piece img ed origin 0x863 0x87c Label.msg.bytes := by
  intro s d p r _ _ buf
  obtain ⟨a,pa,ea⟩ := at863 (p.start f.record)
  obtain ⟨b,pb,eb⟩ := at86a pa
  have prev := p.read pb (by rw [eb,ea]; rfl)
  have arg : gpr b 7 = constantAt ed Label.msg.address := by rw [eb,ea]; rfl
  have len : dword b 6 = word32 Label.msg.bytes.length := by rw [dword,eb]; rfl
  obtain ⟨z,w⟩ := write (j := 0x874) prev.last f.append (invoke86f f.record)
    (unchanged buf pb.mem) arg len (by decide) ((r.move prev.delta).string .msg).supply
  obtain ⟨t,pt⟩ := w.test prev.last f.record check874
  exact ⟨t,pt.before prev (((Fixed.refl s).write ea).write eb)⟩

theorem put8b9 (f : Routines img ed) :
    Piece img ed origin 0x8b9 0x8d2 Label.callId.bytes := by
  intro s d p r _ _ buf
  obtain ⟨a,pa,ea⟩ := at8b9 (p.start f.record)
  obtain ⟨b,pb,eb⟩ := at8c0 pa
  have prev := p.read pb (by rw [eb,ea]; rfl)
  have arg : gpr b 7 = constantAt ed Label.callId.address := by rw [eb,ea]; rfl
  have len : dword b 6 = word32 Label.callId.bytes.length := by rw [dword,eb]; rfl
  obtain ⟨z,w⟩ := write (j := 0x8ca) prev.last f.append (invoke8c5 f.record)
    (unchanged buf pb.mem) arg len (by decide) ((r.move prev.delta).string .callId).supply
  obtain ⟨t,pt⟩ := w.test prev.last f.record check8ca
  exact ⟨t,pt.before prev (((Fixed.refl s).write ea).write eb)⟩

theorem put904 (f : Routines img ed) :
    Piece img ed origin 0x904 0x91d Label.name.bytes := by
  intro s d p r _ _ buf
  obtain ⟨a,pa,ea⟩ := at904 (p.start f.record)
  obtain ⟨b,pb,eb⟩ := at90b pa
  have prev := p.read pb (by rw [eb,ea]; rfl)
  have arg : gpr b 7 = constantAt ed Label.name.address := by rw [eb,ea]; rfl
  have len : dword b 6 = word32 Label.name.bytes.length := by rw [dword,eb]; rfl
  obtain ⟨z,w⟩ := write (j := 0x915) prev.last f.append (invoke910 f.record)
    (unchanged buf pb.mem) arg len (by decide) ((r.move prev.delta).string .name).supply
  obtain ⟨t,pt⟩ := w.test prev.last f.record check915
  exact ⟨t,pt.before prev (((Fixed.refl s).write ea).write eb)⟩

theorem put941 (f : Routines img ed) :
    Piece img ed origin 0x941 0x95a Label.arguments.bytes := by
  intro s d p r _ _ buf
  obtain ⟨a,pa,ea⟩ := at941 (p.start f.record)
  obtain ⟨b,pb,eb⟩ := at948 pa
  have prev := p.read pb (by rw [eb,ea]; rfl)
  have arg : gpr b 7 = constantAt ed Label.arguments.address := by rw [eb,ea]; rfl
  have len : dword b 6 = word32 Label.arguments.bytes.length := by rw [dword,eb]; rfl
  obtain ⟨z,w⟩ := write (j := 0x952) prev.last f.append (invoke94d f.record)
    (unchanged buf pb.mem) arg len (by decide) ((r.move prev.delta).string .arguments).supply
  obtain ⟨t,pt⟩ := w.test prev.last f.record check952
  exact ⟨t,pt.before prev (((Fixed.refl s).write ea).write eb)⟩

theorem put96a (f : Routines img ed) :
    Piece img ed origin 0x96a 0x97f Label.outputId.bytes := by
  intro s d p r _ _ buf
  obtain ⟨a,pa,ea⟩ := at96a (p.start f.record)
  obtain ⟨b,pb,eb⟩ := at971 pa
  have prev := p.read pb (by rw [eb,ea]; rfl)
  have arg : gpr b 7 = constantAt ed Label.outputId.address := by rw [eb,ea]; rfl
  have len : dword b 6 = word32 Label.outputId.bytes.length := by rw [dword,eb]; rfl
  obtain ⟨z,w⟩ := write (j := 0x97b) prev.last f.append (invoke976 f.record)
    (unchanged buf pb.mem) arg len (by decide) ((r.move prev.delta).string .outputId).supply
  obtain ⟨t,pt⟩ := w.test prev.last f.record check97b
  exact ⟨t,pt.before prev (((Fixed.refl s).write ea).write eb)⟩

theorem put98e (f : Routines img ed) :
    Piece img ed origin 0x98e 0x9a3 Label.output.bytes := by
  intro s d p r _ _ buf
  obtain ⟨a,pa,ea⟩ := at98e (p.start f.record)
  obtain ⟨b,pb,eb⟩ := at995 pa
  have prev := p.read pb (by rw [eb,ea]; rfl)
  have arg : gpr b 7 = constantAt ed Label.output.address := by rw [eb,ea]; rfl
  have len : dword b 6 = word32 Label.output.bytes.length := by rw [dword,eb]; rfl
  obtain ⟨z,w⟩ := write (j := 0x99f) prev.last f.append (invoke99a f.record)
    (unchanged buf pb.mem) arg len (by decide) ((r.move prev.delta).string .output).supply
  obtain ⟨t,pt⟩ := w.test prev.last f.record check99f
  exact ⟨t,pt.before prev (((Fixed.refl s).write ea).write eb)⟩

end Writing

end JobChannel.Controller
