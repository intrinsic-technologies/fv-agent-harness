import Harness.Proofs.Controller.DriveFixed
import Harness.Proofs.Controller.EscapeDigit
import Harness.Proofs.Controller.EscapeByteSites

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
variable [DataModel σ] {ed : Edition} {level off len count tag slot : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

open _root_.JobChannel.Harness

theorem highDigit (p : At img s 0xbbf escapeSP) (f : Routines img ed) (r : Constants s ed)
    (value : dword s 0 = word32 ch.toNat) :
    ∃ t, Compiled.Cursor (escapeCode ed) s t 0xbcf ∧ Fixed s t ∧
      gpr t 4 = gpr s 4 ∧ dword t 0 = dword s 0 ∧ gpr t 2 = constantAt ed 0x1ba0 ∧
      octet t 1 = (digit (ch.toNat/16)).toBitVec := by
  have lt := ch.toNat_lt
  obtain ⟨a,pa,ea⟩ := atbbf (p.start f.escape)
  rw [value,widen32 (by omega)] at ea
  obtain ⟨b,pb,eb⟩ := atbc1 pa
  have src : dword a 1 = word32 ch.toNat := by
    rw [dword,ea]; exact shrink32 (by omega)
  rw [src,(nibbles ch).1] at eb
  obtain ⟨c,pc,ec⟩ := atbc4 pb
  have ptr : gpr c 1 + (gpr c 2 <<< 0) + 0 =
      bump (constantAt ed 0x1ba0) (ch.toNat/16) := by rw [ec,eb]; exact digitPtr _ _
  have rc := r.move (Delta.still (hi := 0) pc.mem)
  obtain ⟨read,byte⟩ := rc.digit (i := ch.toNat/16) (by omega)
  obtain ⟨t,pt,et⟩ := atbcb pc (by rw [ptr]; exact read)
  rw [ptr,byte] at et
  refine ⟨t,pt,((((Fixed.refl s).write ea).write eb).write ec).write et,?_,?_,?_,?_⟩
  · rw [et,ec,eb,ea]; rfl
  · rw [dword,et,ec,eb,ea]; rfl
  · rw [et,ec]; rfl
  · rw [octet,et]; exact octet_wide _

theorem lowDigit (p : At img s 0xbd2 escapeSP) (f : Routines img ed) (r : Constants s ed)
    (value : dword s 0 = word32 ch.toNat) (base : gpr s 2 = constantAt ed 0x1ba0) :
    ∃ t, Compiled.Cursor (escapeCode ed) s t 0xbd9 ∧ Fixed s t ∧
      gpr t 4 = gpr s 4 ∧ octet t 0 = (digit (ch.toNat%16)).toBitVec := by
  obtain ⟨a,pa,ea⟩ := atbd2 (p.start f.escape)
  rw [value,(nibbles ch).2] at ea
  have ptr : gpr a 0 + (gpr a 2 <<< 0) + 0 =
      bump (constantAt ed 0x1ba0) (ch.toNat%16) := by
    rw [ea]; change word _ + (gpr s 2 <<< 0) + 0 = _
    rw [base,digitPtr]
  have ra := r.move (Delta.still (hi := 0) pa.mem)
  obtain ⟨read,byte⟩ := ra.digit (i := ch.toNat%16) (by omega)
  obtain ⟨t,pt,et⟩ := atbd5 pa (by rw [ptr]; exact read)
  rw [ptr,byte] at et
  exact ⟨t,pt,((Fixed.refl s).write ea).write et,by rw [et,ea]; rfl,
    by rw [octet,et]; exact octet_wide _⟩

end Writing

end JobChannel.Controller
