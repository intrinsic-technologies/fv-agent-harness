import Harness.Proofs.Controller.ParseReload
import Harness.Proofs.Controller.ParseText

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

theorem skip (p : Active img s 0x5eb) (f : parseCode.found img)
    (l : Loop s size cnt idx pos calls seen) (v : gpr s 13 = word n) (ok : gpr s 0 = 1)
    (bound : pos+n < 2^32) :
    ∃ t, Flow img s t 0x556 locals ∧ Loop t size cnt idx (pos+n) calls seen := by
  obtain ⟨a,pa,len,go,keep⟩ := successful (p.atPc.site f) ok v (by omega)
  obtain ⟨b,pb,eb⟩ := at5f4 pa
  obtain ⟨c,pc,ec⟩ := at5f7 pb
  obtain ⟨d,pd,ed,fd⟩ := at5fa pc
  obtain ⟨t,pt,et⟩ := at5fc pd
  have flag : octet c 1 = 1 := by rw [octet,ec,eb]; exact go
  rw [fd,flag] at pt
  have current := (keep 3 (by decide)).trans l.offset
  have add : word32 n + word32 pos = word32 (pos+n) := by
    rw [Nat.add_comm]; exact (BitVec.ofNat_add ..).symm
  rw [subword len (by omega),subword current (by omega),add,widen32 bound] at eb
  have sum : gpr b 13 = word (pos+n) := by rw [eb]; rfl
  rw [fullword sum bound] at ec
  refine ⟨t,p.read pt ?_ ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [et,ed,ec,eb]; exact keep 4 (by decide)
  · rw [et,ed,ec,eb]; exact keep 5 (by decide)
  · rw [et,ed,ec,eb]; exact (keep 7 (by decide)).trans l.total
  · rw [et,ed,ec,eb]; exact (keep 9 (by decide)).trans l.count
  · rw [et,ed,ec,eb]; exact (keep 14 (by decide)).trans l.index
  · rw [et,ed,ec,eb]; exact (keep 10 (by decide)).trans l.items
  · rw [et,ed,ec,eb]; exact (keep 11 (by decide)).trans l.reply
  · rw [et,ed,ec]; rfl
  · rw [et,ed,ec,eb]; exact (keep 6 (by decide)).trans l.tally
  · rw [et,ed,ec,eb]; exact (keep 12 (by decide)).trans l.used
  · rw [et,ed,ec,eb]; change _ → (gpr a 15).setWidth 8 = 0
    rw [keep 15 (by decide)]; exact l.pending

variable [StackModel σ] [Separate σ]

theorem inspect (p : Active img s 0x5b3) (f : parseCode.found img)
    (text : utfCode.found img) (l : Loop s size cnt idx pos calls seen)
    (v : gpr s 13 = word body.length) (src : Suffix s pos size (body ++ rest))
    (ok : Harness.text body = true) (c : calls < 2^32) (k : seen < 2^32) :
    ∃ t, Flow img s t 0x556 locals ∧ Loop t size cnt idx (pos+body.length) calls seen := by
  have small := sizeLimit src.bound
  have e := src.endAt
  rw [List.length_append] at e
  obtain ⟨a,pa,la,len,ptr⟩ := textAddr p f l v (by omega)
  obtain ⟨b,pb,save,x,n⟩ := spill pa.atEnd f la len ptr small c k (by omega)
  have first := pa.join pb
  obtain ⟨g,pg,after,ret⟩ := invokeText pb.atEnd f text save x n
    (src.move first.patch localSafe) ok
  obtain ⟨d,pd,ld,v',ok'⟩ := reload pg.atEnd f after ret small c k
  obtain ⟨t,pt,result⟩ := skip pd.atEnd f ld v' ok' (by omega)
  exact ⟨t,((first.join pg).join pd).join pt,result⟩

theorem parseBody (p : Active img s 0x57a) (f : parseCode.found img)
    (text : utfCode.found img) (l : LengthAt s size cnt idx pos calls seen tag) (index : idx < 8)
    (src : Suffix s pos size (le32 body.length ++ (body ++ rest)))
    (positive : 0 < body.length) (cap : tag ≠ 7 → body.length ≤ Harness.argsMax)
    (ok : Harness.text body = true) (c : calls < 2^32) (k : seen < 2^32) :
    ∃ t, Flow img s t 0x556 (fields idx 8) ∧
      Loop t size cnt idx (pos+4+body.length) calls seen ∧
      BodyFields t idx (pos+4) body.length := by
  obtain ⟨a,pa,la,v,fieldsAt⟩ := payload p f l index src positive cap
  have bytes : Suffix a (pos+4) size (body ++ rest) :=
    (src.cut (d := le32 body.length)).move pa.patch (fieldSafe _ _)
  obtain ⟨t,pt,lt⟩ := inspect pa.atEnd f text la v bytes ok c k
  have high := rowOrder (i := idx+1) (j := 8) index
  have keep := fieldsAt.keep pt.patch localSafe index high
  rw [rowNext] at high
  exact ⟨t,pa.join (pt.local (by change row idx + 8 ≤ row 8; omega) (Nat.le_refl _)),lt,keep⟩

end Parsing

end JobChannel.Controller
