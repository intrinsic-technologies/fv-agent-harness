import Harness.Proofs.Controller.ParseIdentify
import Harness.Proofs.Controller.ParseMessage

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

variable [StackModel σ] [Separate σ]

theorem parseCall (p : Active img s 0x520) (f : parseCode.found img)
    (text : utfCode.found img) (l : Loop s size cnt idx pos calls keys.length)
    (r : InBounds size cnt idx pos calls keys.length) (table : Known s keys)
    (src : Suffix s pos size ((Harness.Item.call call).encode ++ rest))
    (ok : call.valid = true) (fresh : call.id ∉ keys) (limit : keys.length < 4096) :
    ∃ t, Flow img s t 0x556 (arrays idx keys.length) ∧
      Loop t size cnt idx (pos+(Harness.Item.call call).encode.length) (calls+1)
        (keys.length+1) ∧ RecordAt t idx pos keys.length (.call call) ∧
      Known t (keys ++ [call.id]) := by
  simp only [Harness.Call.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have reply : Suffix s pos size (call.tool.tag :: call.id.length.toUInt8 ::
      (call.id ++ (le32 call.args.length ++ (call.args ++ rest)))) := by
    simpa only [Harness.Item.encode,List.append_assoc,List.cons_append,List.nil_append] using src
  obtain ⟨a,pa,la,code⟩ := decodeTag p f l r reply (by cases call.tool <;> decide)
  rw [splitAtTag,ite_eq_right (show call.tool.tag ≠ 7 by cases call.tool <;> decide)] at pa
  have keysBound := keyOrder table.fit
  have old := table.keep pa.patch (fieldSafe _ _) rfl keysBound
  obtain ⟨b,pb,lb,kb,bytes,tagEq,name⟩ := identify pa.atEnd f la r old
    (reply.tail.move pa.patch (fieldSafe _ _)) ok.1.1.1 ok.1.1.2 fresh limit
  have n := Nat.le_trans r.tally (Nat.le_of_lt r.limit)
  obtain ⟨t,pt,lt,w⟩ := parseBody pb.atEnd f text lb r.limit bytes ok.1.2.1
    (fun _ => ok.1.2.2) ok.2 (by omega) (by omega)
  have both := (pa.expand (q := arrays idx keys.length) (Nat.le_refl _) keysBound
      (fun _ => rfl)).join pb
  have all := both.join (pt.expand (Nat.le_add_right ..) keysBound (fun _ => rfl))
  have tagKept := pt.patch.fieldKept (fieldSafe _ _) r.limit (off := 0)
    (by decide) (by change row idx+0+4 ≤ row idx+8; omega)
  have idKept := pt.patch.fieldKept (fieldSafe _ _) r.limit (off := 4)
    (by decide) (by change row idx+4+4 ≤ row idx+8; omega)
  have bodyData := dataAt (bytes.move pt.patch (fieldSafe _ _))
  rw [endOffset]
  exact ⟨t,all,lt,⟨tagKept.trans (tagEq.trans code),fun _ _ => idKept.trans name,
    w,bodyData.1,bodyData.2⟩,kb.keep pt.patch (fieldSafe _ _) rfl (keyOrder kb.fit)⟩

end Parsing

end JobChannel.Controller
