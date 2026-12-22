import Harness.Proofs.Controller.ParseIdCheck
import Harness.Proofs.Controller.ParseSpill
import Harness.Proofs.Controller.ParseIdStores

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

variable [Separate σ]

theorem reserveId (p : Active img s 0x62e) (f : parseCode.found img)
    (l : LengthAt s size cnt idx pos calls seen tag) (v : gpr s 13 = word n)
    (fit : JobChannel.fits Harness.idMax n) (bound : pos+n ≤ size)
    (limit : size < 2^32) (capacity : seen < 4096) (c : calls < 2^32) :
    ∃ t, Flow img s t 0x651 locals ∧ LengthAt t size cnt idx pos n seen tag ∧
      gpr t 13 = word n ∧ memLoad t.external tallySlot 32 = word32 calls := by
  obtain ⟨a,w⟩ := at62e (p.atPc.site f) (by rw [p.bp]; exact p.space.stack.write _ _)
  rw [p.bp,subword l.tally c] at w
  have first : Flow img s a 0x631 locals := p.spill w
  obtain ⟨t,pt,a',l',v'⟩ := idSpace first.atEnd f (l.same w.regs) (by rw [w.regs,v])
    fit bound limit capacity
  exact ⟨t,first.join ⟨a',.parser pt.encoded,.still pt.mem⟩,l',v',
    by rw [pt.mem]; exact load w (by decide) (by decide)⟩

theorem idSetup (p : Active img s 0x607) (f : parseCode.found img)
    (l : TagAt s size cnt idx pos calls seen tag) (r : InBounds size cnt idx pos calls seen)
    (src : Suffix s (pos+1) size (name.length.toUInt8 :: (name ++ rest)))
    (fit : JobChannel.fits Harness.idMax name.length) (capacity : seen < 4096) :
    ∃ t, Flow img s t 0x651 (fields idx 4) ∧
      LengthAt t size cnt idx (pos+2) name.length seen tag ∧
      gpr t 13 = word name.length ∧ memLoad t.external tallySlot 32 = word32 calls ∧
      memLoad t.external (field idx 4) 32 = word32 seen := by
  have bound := src.endAt
  rw [List.length_cons,List.length_append] at bound
  have small : name.length ≤ 64 := fit.2
  obtain ⟨a,pa,la,va⟩ := idLength p f l r src (by omega)
  obtain ⟨b,pb,eb,val⟩ := idSlot pa.atEnd f la r.limit (idLimit r.used)
  obtain ⟨c,pc,lc,vc,_⟩ := idCheck pb.atEnd f (la.same eb) (by rw [eb,va]) fit
  have used := Nat.le_trans r.tally (Nat.le_of_lt r.limit)
  obtain ⟨t,pt,lt,vt,tally⟩ := reserveId pc.atEnd f lc vc fit (by omega)
    (sizeLimit r.fit) capacity (itemLimit used)
  have last := pc.join pt
  have high := rowOrder (i := idx+1) (j := 8) r.limit
  rw [rowNext] at high
  have item : (fields idx 4).items ≤ row 8 := by change row idx+4 ≤ row 8; omega
  have both := (pa.local (p := fields idx 4) item (Nat.le_refl _)).join pb
  have code := last.patch.fieldKept localSafe r.limit (off := 4)
    (by decide) (by change row idx+4+4 ≤ row 8; omega)
  exact ⟨t,both.join (last.local item (Nat.le_refl _)),lt,vt,tally,code.trans val⟩

end Parsing

end JobChannel.Controller
