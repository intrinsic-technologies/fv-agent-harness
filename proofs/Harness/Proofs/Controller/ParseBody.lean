import Harness.Proofs.Controller.ParseFields
import Harness.Proofs.Controller.ParseCheckLength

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

namespace Parsing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {cnt size calls idx seen next off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

theorem prepare (a : Active img s 0x596) (f : parseCode.found img)
    (l : LengthAt s size cnt idx pos calls seen tag) (v : gpr s 13 = word n)
    (positive : 0 < n) (fit : pos+n ≤ size) (small : size < 2^32)
    (cap : tag ≠ 7 → n ≤ Harness.argsMax) :
    ∃ t, Compiled.Cursor parseCode s t 0x5b3 ∧ Active img t 0x5b3 ∧
      Loop t size cnt idx pos calls seen ∧ gpr t 13 = word n := by
  obtain ⟨b,pb,lb,len,x,sp,bp⟩ := checkLength (a.atPc.site f) l v positive fit small
  obtain ⟨t,pt,et⟩ := checkCap pb.toSite x len cap
  have p := pb.join pt
  exact ⟨t,p,(a.read (p := locals) p (by rw [et]; exact sp) (by rw [et]; exact bp)).atEnd,
    lb.same et,by rw [et]; exact len⟩

variable [Separate σ]

theorem payload (p : Active img s 0x57a) (f : parseCode.found img)
    (l : LengthAt s size cnt idx pos calls seen tag) (index : idx < 8)
    (src : Suffix s pos size (le32 body.length ++ (body ++ rest)))
    (positive : 0 < body.length) (cap : tag ≠ 7 → body.length ≤ Harness.argsMax) :
    ∃ t, Flow img s t 0x5b3 (fields idx 8) ∧ Loop t size cnt idx (pos+4) calls seen ∧
      gpr t 13 = word body.length ∧ BodyFields t idx (pos+4) body.length := by
  have e := src.endAt
  rw [List.length_append,List.length_append,show (le32 body.length).length = 4 from rfl] at e
  have small := sizeLimit src.bound
  have limit : body.length < 2^32 := by omega
  obtain ⟨a,pa,la,n⟩ := readLength p f l src limit
  obtain ⟨b,pb,lb,vb,record⟩ := writeFields pa.atEnd f la index n limit (by omega)
  obtain ⟨t,pt,pc,lt,vt⟩ := prepare pb.atEnd f lb vb positive (by omega) small cap
  have first : Flow img s a 0x589 (fields idx 8) := by
    have high := rowOrder (i := idx+1) (j := 8) index
    rw [rowNext] at high
    exact pa.local (by change row idx+8 ≤ row 8; omega) (Nat.le_refl _)
  refine ⟨t,(first.join pb).join ⟨pc,.parser pt.encoded,.still pt.mem⟩,lt,vt,?_,?_⟩
  · rw [pt.mem,record.offset]
  · rw [pt.mem,record.length]

end Parsing

end JobChannel.Controller
