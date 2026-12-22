import Harness.Proofs.Controller.ParseSkip
import Harness.Proofs.Controller.ParseRecord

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

theorem messageHeader (p : Active img s 0x578) (f : parseCode.found img)
    (l : TagAt s size cnt idx pos calls seen 7) (r : InBounds size cnt idx pos calls seen) :
    ∃ t, Flow img s t 0x57a locals ∧ LengthAt t size cnt idx (pos+1) calls seen 7 := by
  obtain ⟨t,pt,et⟩ := at578 (p.start f)
  rw [fullword l.next r.inc] at et
  refine ⟨t,p.read pt (by rw [et]; rfl) (by rw [et]; rfl),
    ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
  · rw [et]; exact l.total
  · rw [et]; exact l.count
  · rw [et]; exact l.index
  · rw [et]; exact l.items
  · rw [et]; exact l.reply
  · rw [et]; rfl
  · rw [et]; exact l.tally
  · rw [et]; exact l.used
  · rw [et]; exact l.pending
  · rw [et]; exact l.value
  · rw [et]; exact l.row

variable [StackModel σ] [Separate σ]

theorem message (p : Active img s 0x520) (f : parseCode.found img)
    (text : utfCode.found img) (l : Loop s size cnt idx pos calls seen)
    (r : InBounds size cnt idx pos calls seen)
    (src : Suffix s pos size ((Harness.Item.message body).encode ++ rest))
    (ok : (Harness.Item.message body).valid = true) :
    ∃ t, Flow img s t 0x556 (fields idx 0) ∧
      Loop t size cnt idx (pos+(Harness.Item.message body).encode.length) calls seen ∧
      RecordAt t idx pos seen (.message body) := by
  simp only [Harness.Item.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have reply : Suffix s pos size (7 :: (le32 body.length ++ (body ++ rest))) := by
    simpa only [Harness.Item.encode,Harness.Frame.bytes,Harness.Frame.header,
      List.append_assoc,List.cons_append] using src
  obtain ⟨a,pa,la,code⟩ := decodeTag p f l r reply (by decide)
  obtain ⟨b,pb,lb⟩ := messageHeader pa.atEnd f la r
  have high := rowOrder (i := idx+1) (j := 8) r.limit
  have stay : Flow img a b 0x57a (fields idx 8) := by
    rw [rowNext] at high
    exact pb.local (by change row idx+8 ≤ row 8; omega) (Nat.le_refl _)
  have bytes := ((reply.tail.move pa.patch (fieldSafe _ _)).move pb.patch localSafe)
  have n := Nat.le_trans r.tally (Nat.le_of_lt r.limit)
  obtain ⟨t,pt,lt,w⟩ := parseBody pb.atEnd f text lb r.limit bytes ok.1.1
    (fun h => (h rfl).elim) ok.2 (itemLimit n) (idLimit r.used)
  have path := stay.join pt
  have all := pa.join (path.expand (q := fields idx 0)
    (by change row idx+0 ≤ row idx+8; omega) (Nat.le_refl _) (fun e => e))
  have kept := path.patch.fieldKept (fieldSafe _ _) r.limit (off := 0)
    (by decide) (by change row idx+0+4 ≤ row idx+8; omega)
  have bodyData := dataAt (bytes.move pt.patch (fieldSafe _ _))
  rw [endOffset]
  exact ⟨t,all,lt,kept.trans code,by intro c eq; contradiction,w,bodyData.1,bodyData.2⟩

end Parsing

end JobChannel.Controller
