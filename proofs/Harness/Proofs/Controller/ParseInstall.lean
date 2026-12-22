import Harness.Proofs.Controller.ParseFinishId
import Harness.Proofs.Controller.ParseDistinct
import Harness.Proofs.Controller.ParseCopy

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

theorem installId (p : Active img s 0x651) (f : parseCode.found img)
    (l : LengthAt s size cnt idx pos d.length keys.length tag) (v : gpr s 13 = word d.length)
    (tally : memLoad s.external tallySlot 32 = word32 calls)
    (table : Known s keys) (src : Suffix s pos size (d ++ rest))
    (fit : JobChannel.fits Harness.idMax d.length) (valid : d.all Harness.idChar = true)
    (fresh : d ∉ keys) (limit : keys.length < 4096) (few : calls+1 < 2^32) :
    ∃ t, Flow img s t 0x57a (names keys.length) ∧
      LengthAt t size cnt idx (pos+d.length) (calls+1) (keys.length+1) tag ∧
      Known t (keys ++ [d]) := by
  have bound := src.fit
  rw [List.length_append] at bound
  have last : replyMax < 2^32 := by decide
  obtain ⟨a,pa,ra,la,k⟩ := idSave p f l v tally (by omega) (by omega)
  have left := keyOrder (i := keys.length) (j := 4096) table.fit
  have ta := table.keep pa.patch localSafe rfl left
  have sa := src.move pa.patch localSafe
  have ptr := sa.prefix pa.atEnd.space
  rw [← ra.ptr] at ptr
  obtain ⟨b,pb,qb⟩ := distinctId pa.atEnd f ta ptr fit fresh la ra.len k
  have path := pa.extend pb (qb 4 (by decide)) (qb 5 (by decide))
  obtain ⟨c,pc,rc,lc,mem⟩ := copyId path.atEnd f (ra.keep qb) (la.same pb.mem)
    fit limit (src.move path.patch localSafe) valid
  obtain ⟨t,pt,lt,h,num⟩ := finishId pc.atEnd f rc lc mem fit limit (by omega) few
  have all := ((path.local (p := names keys.length) (Nat.le_refl _) left).join pc).join pt
  exact ⟨t,all,lt,table.push all.patch h num⟩

end Parsing

end JobChannel.Controller
