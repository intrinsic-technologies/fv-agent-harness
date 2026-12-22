import Harness.Proofs.Controller.BadLength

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

variable [StackModel σ]

theorem failedText (p : Active img s 0x5eb) (f : parseCode.found img)
    (flag : octet s 15 = 0) (no : gpr s 0 = 0) : BadRow img s := by
  obtain ⟨a,pa,ea,fa,za⟩ := at5eb (p.start f)
  obtain ⟨b,pb,eb,fb⟩ := at5ed pa
  obtain ⟨c,pc,ec⟩ := at5f0 pb
  have off : cond a 5 = false := by rw [fa,dword,no]; rfl
  rw [off] at eb
  obtain ⟨d,pd,ed⟩ := at5f4 pc
  obtain ⟨g,pg,eg⟩ := at5f7 pd
  obtain ⟨h,ph,eh,fh⟩ := at5fa pg
  obtain ⟨j,pj,ej⟩ := at5fc ph
  have zero : octet g 1 = 0 := by rw [octet,eg,ed,ec,eb]; exact narrow 0 _
  have failed : cond h 5 = false := by rw [fh,zero]; rfl
  rw [failed] at pj
  obtain ⟨t,pt,et⟩ := at602 pj
  have path := p.read (p := locals) pt (by rw [et,ej,eh,eg,ed,ec,eb,ea]; rfl)
    (by rw [et,ej,eh,eg,ed,ec,eb,ea]; rfl)
  exact (pendingFail path.atEnd (by rw [octet,et,ej,eh,eg,ed,ec,eb,ea]; exact flag)).before path

variable [Separate σ]

theorem invalidText (p : Active img s 0x5b3) (f : parseCode.found img)
    (text : utfCode.found img) (l : Loop s size cnt idx pos calls seen)
    (v : gpr s 13 = word body.length) (src : Suffix s pos size (body ++ rest))
    (pending : idx < cnt) (no : Harness.text body ≠ true) (c : calls < 2^32) (k : seen < 2^32) :
    BadRow img s := by
  have small := sizeLimit src.bound
  have e := src.endAt
  rw [List.length_append] at e
  obtain ⟨a,pa,la,len,ptr⟩ := textAddr p f l v (by omega)
  obtain ⟨b,pb,save,x,n⟩ := spill pa.atEnd f la len ptr small c k (by omega)
  have first := pa.join pb
  obtain ⟨g,pg,after,ret⟩ := invokeVerdict pb.atEnd f text save x n
    (src.move first.patch localSafe)
  rw [ite_eq_right no] at ret
  obtain ⟨d,pd,ld,v',ok'⟩ := reload pg.atEnd f after ret small c k
  exact (failedText pd.atEnd f (ld.pending pending) ok').before ((first.join pg).join pd)

end Parsing

end JobChannel.Controller
