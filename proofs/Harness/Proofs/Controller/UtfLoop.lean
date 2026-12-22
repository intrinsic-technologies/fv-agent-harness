import Harness.Proofs.Controller.UtfRepeat
import Harness.Proofs.Controller.UtfSpecial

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

namespace UTF8
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ch y₀ b₀ : UInt8} {ys rest tail : Bytes}

variable [StackModel σ]

theorem multibyte (h : Site utfCode s 0xa0a) (q : Scalar ch y₀ ys)
    (r : Scan s (ch :: ((y₀ :: ys) ++ rest))) :
    ∃ t, Compiled.Cursor utfCode s t 0xa0a ∧ Fixed s t ∧ Scan t rest := by
  have low := q.low
  have nz : ch ≠ 0 := by intro e; rw [e] at low; contradiction
  obtain ⟨a,pa,fa,ra,x,_⟩ := lead h r nz
  rw [branch,ite_eq_right (by omega)] at pa
  obtain ⟨b,pb,fb,rb,k⟩ := pending pa.toSite q ra x
  obtain ⟨c,pc,fc,rc⟩ := special (ch := ch) pb.toSite
    ⟨q.shortest3,q.scalar3,q.shortest4,q.scalar4⟩ rb k
  obtain ⟨d,pd,fd,rd⟩ := startTrail pc.toSite rc
  obtain ⟨t,pt,ft,rt⟩ := trail pd.toSite rd q.checked
  exact ⟨t,(((pa.join pb).join pc).join pd).join pt,(((fa.then fb).then fc).then fd).then ft,rt⟩

theorem loop (h : Site utfCode s 0xa0a) (r : Scan s raw) (valid : Units raw) :
    ∃ t, Compiled.Cursor utfCode s t 0xaf8 ∧ Fixed s t ∧ gpr t 0 = 1 := by
  induction valid generalizing s with
  | nil =>
    obtain ⟨a,pa,ea,fa⟩ := ata0a (Compiled.start h)
    obtain ⟨t,pt,et⟩ := ata0c pa
    rw [fa,r.len] at pt
    exact ⟨t,pt,((Fixed.refl s).same ea).same et,by rw [et,ea]; exact r.acc⟩
  | ascii lo hi _ ih =>
    obtain ⟨a,pa,fa,ra,_⟩ := lead h r lo
    rw [branch,ite_eq_left hi] at pa
    obtain ⟨b,pb,fb,rb⟩ := ascii pa.toSite ra
    obtain ⟨t,pt,ft,succ⟩ := ih pb.toSite rb
    exact ⟨t,(pa.join pb).join pt,(fa.then fb).then ft,succ⟩
  | more scalar _ ih =>
    obtain ⟨a,pa,fa,ra⟩ := multibyte h scalar r
    obtain ⟨t,pt,ft,succ⟩ := ih pa.toSite ra
    exact ⟨t,pa.join pt,fa.then ft,succ⟩

theorem startCheck (h : Site utfCode s 0x9f1) (src : ByteSource s (gpr s 7) raw)
    (len : dword s 6 = word32 raw.length) (bound : raw.length < 2^32) :
    ∃ t, Compiled.Cursor utfCode s t 0xa0a ∧ Fixed s t ∧ Scan t raw := by
  obtain ⟨a,pa,ea⟩ := at9f1 (Compiled.start h)
  obtain ⟨b,pb,eb⟩ := at9f4 pa
  obtain ⟨c,pc,ec⟩ := at9f9 pb
  have scan : Scan c raw := by
    refine ⟨?_,?_,bound,?_⟩
    · rw [ec,eb]; rfl
    · rw [dword,ec,eb,ea]; exact len
    · rw [ec,eb,ea]; exact sameBytes src pc.mem
  exact ⟨c,pc,(((Fixed.refl s).write ea).write eb).same ec,scan⟩

theorem body (h : Site utfCode s 0x9f1) (src : ByteSource s (gpr s 7) raw)
    (len : dword s 6 = word32 raw.length) (bound : raw.length < 2^32)
    (valid : Harness.text raw = true) :
    ∃ t, Compiled.Cursor utfCode s t 0xaf8 ∧ Fixed s t ∧ gpr t 0 = 1 := by
  obtain ⟨c,pc,fc,scan⟩ := startCheck h src len bound
  obtain ⟨t,pt,ft,ok⟩ := loop pc.toSite scan (units valid)
  exact ⟨t,pc.join pt,fc.then ft,ok⟩

end UTF8

end JobChannel.Controller
