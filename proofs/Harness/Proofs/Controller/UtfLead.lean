import Harness.Proofs.Controller.UtfLeadSites
import Harness.Proofs.Controller.UtfState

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

theorem nextByte (h : Site utfCode s 0xa02) (clear : octet s 1 = 0) :
    ∃ t, Compiled.Cursor utfCode s t 0xa0a ∧ gpr t = gpr s := by
  obtain ⟨a,p,e,f⟩ := ata02 (Compiled.start h)
  obtain ⟨t,q,r⟩ := ata04 p
  rw [f,clear] at q
  exact ⟨t,q,r.trans e⟩

theorem ascii (h : Site utfCode s 0xa00) (state : Scan s raw) :
    ∃ t, Compiled.Cursor utfCode s t 0xa0a ∧ Fixed s t ∧ Scan t raw := by
  obtain ⟨a,p,e⟩ := ata00 (Compiled.start h)
  have clear : octet a 1 = 0 := by
    rw [octet,e,BitVec.xor_self]
    rfl
  obtain ⟨t,q,r⟩ := nextByte p.toSite clear
  refine ⟨t,p.join q,((Fixed.refl s).write e).same r, state.move (q.mem.trans p.mem) ?_ ?_ ?_⟩
  · rw [r,e]; rfl
  · unfold dword; rw [r,e]; rfl
  · rw [r,e]; rfl

theorem fetchByte (h : Site utfCode s 0xa0a) (r : Scan s (ch :: raw)) :
    ∃ t, Compiled.Cursor utfCode s t 0xa1d ∧ Fixed s t ∧ Scan t raw ∧
      gpr t 9 = ch.toBitVec.setWidth 64 ∧ octet t 1 = 1 := by
  obtain ⟨a,pa,ea,fa⟩ := ata0a (Compiled.start h)
  obtain ⟨b,pb,eb⟩ := ata0c pa
  rw [fa,r.len,nonzero (by simp) r.size] at pb
  have bytes : ByteSource b (gpr b 7) (ch :: raw) := by
    rw [eb,ea]; exact sameBytes r.src pb.mem
  obtain ⟨c,pc,ec⟩ := ata12 pb (readAt bytes)
  obtain ⟨d,pd,ed⟩ := ata16 pc
  obtain ⟨e,pe,ee⟩ := ata19 pd
  obtain ⟨t,pt,et⟩ := ata1b pe
  rw [firstByte bytes] at ec
  have initial : dword d 6 = word32 (raw.length+1) := by
    rw [dword,ed,ec,eb,ea]; exact r.len
  have small := r.size
  rw [List.length_cons] at small
  have len : dword t 6 = word32 raw.length := by
    rw [dword,et,ee,initial,decrease]
    change ((word32 raw.length).setWidth 64).setWidth 32 = _
    rw [widen32 (by omega),shrink32 (by omega)]
  refine ⟨t,pt,((((((Fixed.refl s).same ea).same eb).write ec).write ed).write ee).write et,
    ⟨?_,len,by omega,advance bytes (pt.mem.trans pb.mem.symm) ?_⟩,?_,?_⟩
  · rw [et,ee,ed,ec,eb,ea]; exact r.acc
  · rw [et,ee,ed,ec]; rfl
  · rw [et,ee,ed,ec]; rfl
  · rw [octet,et]; exact narrow _ _

def branch (x : UInt8) : Nat := if x.toNat < 128 then 0xa00 else 0xa27

theorem select (h : Site utfCode s 0xa1d) (x : gpr s 9 = ch.toBitVec.setWidth 64)
    (nz : ch ≠ 0) : ∃ t, Compiled.Cursor utfCode s t (branch ch) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,fa⟩ := ata1d (Compiled.start h)
  obtain ⟨b,pb,eb⟩ := ata20 pa
  rw [fa,dword,x,byte32,byteNonzero nz] at pb
  obtain ⟨c,pc,ec,fc⟩ := ata22 pb
  obtain ⟨t,pt,et⟩ := ata25 pc
  rw [fc,octet,eb,ea,x,octet_wide,BitVec.msb_eq_decide] at pt
  refine ⟨t,?_,et.trans (ec.trans (eb.trans ea))⟩
  change Compiled.Cursor utfCode s t (if !decide (128 ≤ ch.toNat) then 0xa00 else 0xa27) at pt
  simpa [branch] using pt

theorem lead (h : Site utfCode s 0xa0a) (r : Scan s (ch :: raw)) (nz : ch ≠ 0) :
    ∃ t, Compiled.Cursor utfCode s t (branch ch) ∧ Fixed s t ∧ Scan t raw ∧
      gpr t 9 = ch.toBitVec.setWidth 64 ∧ octet t 1 = 1 := by
  obtain ⟨a,p,f,m,x,tag⟩ := fetchByte h r
  obtain ⟨t,q,e⟩ := select p.toSite x nz
  exact ⟨t,p.join q,f.same e,m.move q.mem (by rw [e])
    (by unfold dword; rw [e]) (by rw [e]),by rw [e]; exact x,by rw [octet,e]; exact tag⟩

end UTF8

end JobChannel.Controller
