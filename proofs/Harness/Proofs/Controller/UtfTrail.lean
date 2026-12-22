import Harness.Proofs.Controller.UtfReserve
import Harness.Proofs.Controller.UtfTailSites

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

structure Trail (s : X86.State σ) (ch : UInt8) (ys rest : Bytes) : Prop where
  acc : gpr s 0 = 1
  src : ByteSource s (gpr s 7) (ch :: (ys ++ rest))
  left : dword s 2 = word32 ys.length
  fit : ys.length < 2^32
  count : dword s 8 = word32 rest.length
  bound : rest.length < 2^32

theorem startTrail (h : Site utfCode s 0xaa3) (r : Pending s (ch :: ys) rest) :
    ∃ t, Compiled.Cursor utfCode s t 0xab0 ∧ Fixed s t ∧ Trail t ch ys rest := by
  obtain ⟨a,pa,ea⟩ := ataa3 (Compiled.start h)
  obtain ⟨t,pt,et⟩ := ataa5 pa
  have small := r.fit
  rw [List.length_cons] at small
  refine ⟨t,pt,((Fixed.refl s).write ea).same et,?_,?_,?_,by omega,?_,r.bound⟩
  · rw [et,ea]; exact r.acc
  · rw [et,ea]; exact sameBytes r.src pt.mem
  · rw [dword,et,ea,r.left,List.length_cons,decrease]
    change ((word32 ys.length).setWidth 64).setWidth 32 = _
    rw [widen32 (by omega),shrink32 (by omega)]
  · rw [dword,et,ea]; exact r.count

structure Checked (s : X86.State σ) (ys rest : Bytes) : Prop where
  acc : gpr s 0 = 1
  src : ByteSource s (gpr s 7) (ys ++ rest)
  left : dword s 2 = word32 ys.length - 1
  fit : ys.length < 2^32
  more : octet s 6 = (if ys.length < 1 then 1 else 0)
  count : dword s 8 = word32 rest.length
  bound : rest.length < 2^32

theorem trailByte (h : Site utfCode s 0xab0) (r : Trail s ch ys rest) :
    ∃ t, Compiled.Cursor utfCode s t 0xac0 ∧ Fixed s t ∧ Checked t ys rest ∧
      octet t 1 = (ch.toBitVec &&& 0xc0) := by
  obtain ⟨a,pa,ea⟩ := atab0 (Compiled.start h) (readAt r.src)
  obtain ⟨b,pb,eb⟩ := atab3 pa
  obtain ⟨c,pc,ec⟩ := atab6 pb
  obtain ⟨d,pd,ed,fd⟩ := atab9 pc
  obtain ⟨t,pt,et⟩ := atabc pd
  rw [firstByte r.src] at ea
  have count : dword c 2 = word32 ys.length := by rw [dword,ec,eb,ea]; exact r.left
  have cont : octet b 1 = ch.toBitVec := by rw [octet,eb,ea]; exact octet_wide _
  rw [fd,count,natWord32 r.fit] at et
  rw [cont] at ec
  refine ⟨t,pt,(((((Fixed.refl s).write ea).write eb).write ec).write ed).write et,
    ⟨?_,advance r.src pt.mem ?_,?_,r.fit,?_,?_,r.bound⟩,?_⟩
  · rw [et,ed,ec,eb,ea]; exact r.acc
  · rw [et,ed,ec,eb,ea]; rfl
  · rw [dword,et,ed,count]
    exact BitVec.setWidth_setWidth_of_le _ (by decide) |>.trans (BitVec.setWidth_eq _)
  · rw [octet,et]
    change (mergeGPR 8 (if decide (ys.length < 1) then 1 else 0) (gpr d 6)).setWidth 8 = _
    rw [narrow]; simp
  · rw [dword,et,ed,ec,eb,ea]; exact r.count
  · rw [octet,et,ed,ec]; exact narrow _ _

theorem inspectTrail (h : Site utfCode s 0xab0) (r : Trail s ch ys rest)
    (ok : Continuation ch) :
    ∃ t, Compiled.Cursor utfCode s t 0xac0 ∧ Fixed s t ∧ Checked t ys rest ∧ octet t 1 = 0x80 := by
  obtain ⟨t,p,f,k,b⟩ := trailByte h r
  exact ⟨t,p,f,k,b.trans (masked ok)⟩

end UTF8

end JobChannel.Controller
