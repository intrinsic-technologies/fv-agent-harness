import Harness.Proofs.Controller.BadDuplicate
import Harness.Proofs.Controller.BadSymbolSites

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

variable {tool : Harness.Tool} {stage : Limit} {offset height len : Nat}
  {more tail candidate pad after : Bytes} {m w y₀ z : X86.State σ}
open _root_.JobChannel.Harness

def rejected (ch : UInt8) : Prop :=
  digit ch = false ∧ letter ch = false ∧ (ch.toBitVec == 95) = false ∧
    ((ch.toBitVec.setWidth 64).setWidth 32 == 45) = false

omit [Bindings] in
theorem disallowed (ch : UInt8) (h : idChar ch ≠ true) : rejected ch := by
  have check : ∀ j : Fin 256, idChar j.val.toUInt8 ≠ true → rejected j.val.toUInt8 := by
    unfold rejected
    decide +kernel
  have back : ch.toNat.toUInt8 = ch := UInt8.toNat_inj.mp (encodeSize ch.toNat_lt)
  have test := check ⟨ch.toNat,ch.toNat_lt⟩
  change idChar ch.toNat.toUInt8 ≠ true → rejected ch.toNat.toUInt8 at test
  rw [back] at test
  exact test h

theorem rejectChar (h : Site parseCode s 0x75c)
    (v : gpr s 2 = ch.toBitVec.setWidth 64) (bad : idChar ch ≠ true) :
    ∃ t, Compiled.Cursor parseCode s t 0x786 ∧ TestStep s t := by
  obtain ⟨nd,nl,nu,nh⟩ := disallowed ch bad
  obtain ⟨a,pa,ka⟩ := digits h v
  rw [nd] at pa
  obtain ⟨b,pb,kb⟩ := letters pa.toSite ((ka 2 (by decide)).trans v)
  rw [nl] at pb
  have keep := ka.then kb
  have val := (keep 2 (by decide)).trans v
  obtain ⟨c,pc,ec,fc⟩ := at777 (pa.join pb)
  obtain ⟨d,pd,ed⟩ := at77a pc
  rw [fc,octet,val,octet_wide,nu] at pd
  obtain ⟨e,pe,ee⟩ := at77c pd
  obtain ⟨g,pg,eg,fg⟩ := at780 pe
  obtain ⟨t,pt,et⟩ := at784 pg
  rw [fg,dword,ee,octet,ed,ec,val,octet_wide] at pt
  change Compiled.Cursor parseCode s t (if ((ch.toBitVec.setWidth 64).setWidth 32 == 45)
    then 0x730 else 0x786) at pt
  rw [nh] at pt
  exact ⟨t,pt,((((keep.same ec).same ed).write ee).same eg).same et⟩

variable [StackModel σ]

theorem symbolExit (p : Active img s 0x786) (f : parseCode.found img)
    (live : octet s 8 = 1) (flag : octet s 15 = 0) : BadRow img s := by
  obtain ⟨a,pa,ea,fa⟩ := at786 (p.start f)
  obtain ⟨b,pb,eb⟩ := at78a pa
  have next : cond a 4 = false := by rw [fa,live]; rfl
  rw [next] at pb
  obtain ⟨c,pc,ec⟩ := at78c pb
  rw [BitVec.xor_self] at ec
  have keep := (((Quiet.refl s).same ea).same eb).write ec
  have base := (keep 5 (by decide)).trans p.bp
  have space := p.space.move (Binary.Change.still (lo := 0) (hi := 0) pc.mem)
  obtain ⟨d,pd,ed⟩ := at78f pc (by rw [base]; exact space.stack.read _ _)
  have m := p.space.move (Binary.Change.still (lo := 0) (hi := 0) pd.mem)
  have bp : gpr d 5 = basePtr := by rw [ed]; exact base
  obtain ⟨e,pe,ee⟩ := at793 pd (by rw [bp]; exact m.stack.read _ _)
  obtain ⟨g,pg,eg⟩ := at797 pe
  obtain ⟨j,pj,ej⟩ := at79e pg
  obtain ⟨t,pt,et⟩ := at7a5 pj
  have path := p.read (p := locals) pt
    (by rw [et,ej,eg,ee,ed]; exact keep 4 (by decide))
    (by rw [et,ej,eg,ee,ed]; exact keep 5 (by decide))
  have no : octet t 8 = 0 := by rw [octet,et,ej,eg,ee,ed,ec]; rfl
  have bad : octet t 15 = 0 := by rw [octet,et,ej,eg,ee,ed,ec,eb,ea]; exact flag
  exact (fail649 path.atEnd f bad no).before path

end Parsing

end JobChannel.Controller
