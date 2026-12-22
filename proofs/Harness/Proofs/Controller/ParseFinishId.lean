import Harness.Proofs.Controller.ParseCalls
import Harness.Proofs.Controller.ParseIdSave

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
variable [DataModel σ] {cnt size calls idx seen off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

variable [Separate σ] [StackModel σ]

theorem finishId (p : Active img s 0x7aa) (f : parseCode.found img)
    (args : IdArgs s size cnt idx pos d.length tag) (l : IdLocals s cnt calls k d.length)
    (mem : Resident s.external (idByte k 1) d)
    (fit : JobChannel.fits Harness.idMax d.length) (limit : k < 4096)
    (small : pos+d.length < 2^32) (few : calls+1 < 2^32) :
    ∃ t, Flow img s t 0x57a (names k) ∧
      LengthAt t size cnt idx (pos+d.length) (calls+1) (k+1) tag ∧
      KeyAt t k d ∧ memLoad t.external seenAddr 32 = word32 (k+1) := by
  have len : d.length ≤ 64 := fit.2
  have first := idNat (off := 0) limit (by decide)
  have base := idNat (off := 1) limit (by decide)
  have low : seenAddr.toNat + 4 ≤ key 0 := by decide
  have high : key 4096 ≤ indexSlot.toNat := by decide
  have left := keyOrder (Nat.zero_le k)
  have right := keyOrder (i := k+1) (j := 4096) limit
  rw [keyNext] at right
  have last := indexSlot.isLt
  have space : (idByte k 1).toNat + d.length ≤ 2^64 := by omega
  obtain ⟨a,pa,qa,used,num,ca⟩ := recordCount p f l limit
  have la := l.below ca (by decide)
  obtain ⟨b,pb,r,val,cb⟩ := recordLength pa.atEnd f la (args.keep qa) used limit (by omega)
  have lb := la.below cb (by omega)
  obtain ⟨t,pt,active,end_⟩ := afterId pb.atEnd f lb r small few
  have id := cb.higher (ca.higher mem (by omega) space) (by omega) space
  refine ⟨t,(pa.join pb).join ⟨active,.parser pt.encoded,.still pt.mem⟩,end_,
    ⟨limit,fit,by rw [pt.mem,val],by rw [pt.mem]; exact id⟩,?_⟩
  rw [pt.mem,readBelow cb (by change seenAddr.toNat + 4 ≤ _; omega)
    (Nat.le_of_lt (idByte k 0).isLt),num]

end Parsing

end JobChannel.Controller
