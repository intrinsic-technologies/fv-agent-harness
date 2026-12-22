import Harness.Proofs.Controller.EscapeCheck
import Harness.Proofs.Controller.DriveConstants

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

variable [Separate σ] [StackModel σ]

theorem backslash (p : At img s 0xbfa escapeSP) (f : Routines img ed)
    (r : Constants s ed) (buf : Buffer s d) :
    ∃ t, Checked img s t escapeSP 0xc0f 0xc3e d [92] := by
  obtain ⟨a,pa,ea⟩ := atbfa (p.start f.escape)
  obtain ⟨b,pb,eb⟩ := atc01 pa
  have prev := p.read pb (by rw [eb,ea]; rfl)
  have arg : gpr b 7 = constantAt ed Label.slash.address := by rw [eb,ea]; rfl
  have len : dword b 6 = word32 Label.slash.bytes.length := by rw [dword,eb]; rfl
  obtain ⟨z,w⟩ := write (j := 0xc0b) prev.last f.append (invokec06 f.escape)
    (unchanged buf pb.mem) arg len (by decide) ((r.move prev.delta).string .slash).supply
  obtain ⟨t,pt⟩ := w.test prev.last f.escape checkc0b
  exact ⟨t,pt.before prev (((Fixed.refl s).write ea).write eb)⟩

theorem directByte (p : At img s 0xc0f escapeSP) (f : Routines img ed)
    (src : Stable s (gpr s 3) [ch]) (buf : Buffer s d) :
    ∃ t, Checked img s t escapeSP 0xc20 0xc3e d [ch] := by
  obtain ⟨a,pa,ea⟩ := atc0f (p.start f.escape)
  obtain ⟨b,pb,eb⟩ := atc12 pa
  have prev := p.read pb (by rw [eb,ea]; rfl)
  have arg : gpr b 7 = gpr s 3 := by rw [eb,ea]; rfl
  have len : dword b 6 = word32 [ch].length := by rw [dword,eb]; rfl
  obtain ⟨z,w⟩ := write (j := 0xc1c) prev.last f.append (invokec17 f.escape)
    (unchanged buf pb.mem) arg len (by change 1 < 2^32; decide) (src.move prev.delta).supply
  obtain ⟨t,pt⟩ := w.test prev.last f.escape checkc1c
  exact ⟨t,pt.before prev (((Fixed.refl s).write ea).write eb)⟩

theorem slashedByte (p : At img s 0xbfa escapeSP) (f : Routines img ed)
    (r : Constants s ed) (src : Stable s (gpr s 3) [ch]) (buf : Buffer s d) :
    ∃ t, Checked img s t escapeSP 0xc20 0xc3e d [92,ch] := by
  obtain ⟨a,pa⟩ := backslash p f r buf
  by_cases fit : d.length + [92].length ≤ maxRequest
  · have src' := src.move pa.flow.delta
    rw [← pa.fixed 3 (by decide)] at src'
    obtain ⟨t,pt⟩ := directByte (pa.good fit) f src' (pa.buf fit)
    exact ⟨t,pa.then fit pt⟩
  · exact ⟨a,pa.stop (data := [ch]) fit⟩

end Writing

end JobChannel.Controller
