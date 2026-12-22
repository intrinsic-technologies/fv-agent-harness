import Harness.Proofs.Controller.SizeDigit
import Harness.Proofs.Controller.SuffixSites
import Harness.Proofs.Controller.Buffer
import Harness.Proofs.Controller.Frame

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

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] [Separate σ]

def headerEnd := headerAddr.toNat+5

theorem tagAndSetup (file : sendCode.found img) (p : Placed img s 0xbb)
    (room : Span s headerAddr 5) (addr : gpr s 6 = headerAddr) :
    ∃ t, Compiled.Route sendCode s t ∧ SizeLoop img s 0 t ∧ Binary.Change s t headerAddr.toNat sizeAddr.toNat ∧
      Resident t.external headerAddr [0x10] := by
  obtain ⟨a,w⟩ := atbb (p.site file)
    (by rw [addr,show headerAddr + 0 = headerAddr by rfl]; simpa only [bump_zero] using room.bytes 0 (by decide))
  rw [addr,show headerAddr + 0 = headerAddr by rfl] at w
  have pa := p.modified w.change (by decide) w.ready w.rip
  obtain ⟨b,hb,eb⟩ := atbe (Compiled.start (pa.site file))
  obtain ⟨u,hu,eu⟩ := atc1 hb
  obtain ⟨c,hc,ec⟩ := atc4 hu
  obtain ⟨t,ht,et⟩ := atc6 hc
  refine ⟨t,.cons (by rw [Member,p.rip]; decide) w.checked ht.encoded,⟨pa.advance ht,?_,?_,?_⟩,
    w.change.then (.still ht.mem),?_⟩
  · intro r off
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    rw [et,ec,eu,eb,w.regs]
    simp only [setReg,off.1,off.2.1,↓reduceIte]
  · rw [et,ec,BitVec.xor_self]; rfl
  · rw [et,ec,eu,eb,w.regs,addr,bump_zero]; rfl
  · rw [ht.mem]
    exact one_byte w.read

private theorem envelopeAt (file : sendCode.found img) (p : FrameAt img s 0xbb n vs)
    (addr : gpr s 6 = headerAddr)
    (room : Span s headerAddr 5) (high : headerEnd ≤ (stackPtr s).toNat)
    (buf : Buffer s d) (count : gpr s 14 = word d.length) :
    ∃ t, FrameAt img t 0xe4 n vs ∧ Compiled.Route sendCode s t ∧ Keep s t [0,1,2] ∧
      Binary.Change s t headerAddr.toNat headerEnd ∧ Buffer t d ∧
      Resident t.external headerAddr (Harness.Frame.request d).header ∧ gpr t 1 = 32 := by
  obtain ⟨a,start,init,ch,tag⟩ := tagAndSetup file p.toPlaced room addr
  obtain ⟨t,path,last,kept,delta,sz,cx⟩ := putSize file init
    ((room.move ch).part (i := 1) (j := 4) (by decide) (by decide))
  have all : Binary.Change s t headerAddr.toNat headerEnd :=
    (ch.expand (Nat.le_refl _) (by decide)).then
      (delta.expand (by decide) (Nat.le_refl _))
  have under : d.length < 2^32 := by have := buf.size; unfold maxRequest at this; omega
  rw [dword,count,shrink32 under,natWord32 under] at sz
  have first := delta.resident tag (by decide) (by decide)
  exact ⟨t,⟨last,p.bank.next (kept 4 (by decide)) all high⟩,start.join path,kept,all,
    buf.later all (by decide) (by decide),first.append sz,cx⟩

omit [Separate σ] in
/-- At the loop head EBX already excludes the five-byte frame header.
The carry flag from the 32-bit subtraction decides whether the body can be sent. -/
theorem chargeRequest (p : Site sendCode s 0xab)
    (count : gpr s 14 = word i) (balance : gpr s 3 = word j)
    (size : i < 2^32) (small : j < 2^32) :
    ∃ t, Compiled.Cursor sendCode s t (if i ≤ j then 0xb4 else 0x448) ∧
      gpr t = setReg (gpr s) 3 ((word32 j - word32 i).setWidth 64) := by
  obtain ⟨a,pa,ea,fa⟩ := atab (Compiled.start p)
  obtain ⟨t,pt,et⟩ := atae pa
  rw [dword,balance,shrink32 small,dword,count,shrink32 size] at fa ea
  rw [fa,natWord32 small,natWord32 size] at pt
  refine ⟨t,?_,et.trans ea⟩
  by_cases fit : i ≤ j
  · rw [ite_eq_left fit]
    rw [decide_eq_false (Nat.not_lt.mpr fit)] at pt
    exact pt
  · rw [ite_eq_right fit]
    rw [decide_eq_true (Nat.lt_of_not_ge fit)] at pt
    exact pt

theorem localEnvelope (file : sendCode.found img) (p : FrameAt img s 0xab n vs)
    (room : Span s headerAddr 5) (high : headerEnd ≤ (stackPtr s).toNat)
    (buf : Buffer s d) (count : gpr s 14 = word d.length)
    (balance : gpr s 3 = word (j-5)) (small : j < 2^32) (paid : Harness.requestCost d ≤ j) :
    ∃ t, FrameAt img t 0xe4 n vs ∧ Compiled.Route sendCode s t ∧ Keep s t [0,1,2,3,6] ∧
      Binary.Change s t headerAddr.toNat headerEnd ∧ Buffer t d ∧
      gpr t 3 = word (j - Harness.requestCost d) ∧ gpr t 6 = headerAddr ∧
      Resident t.external headerAddr (Harness.Frame.request d).header ∧ gpr t 1 = 32 := by
  unfold Harness.requestCost at paid ⊢
  have fit : d.length ≤ j-5 := by omega
  have under : d.length < 2^32 := by omega
  obtain ⟨a,pa,ea⟩ := chargeRequest (p.site file) count balance under (by omega)
  rw [ite_eq_left fit] at pa
  obtain ⟨b,pb,eb⟩ := atb4 pa
  have sp : stackPtr b = stackPtr s := by change gpr b 4 = _; rw [eb,ea]; rfl
  have addr : gpr b 6 = headerAddr := by rw [eb]; rfl
  have ch := Binary.Change.still (lo := headerAddr.toNat) (hi := headerEnd) pb.mem
  obtain ⟨t,pt,path,keep,delta,packet,head,cx⟩ := envelopeAt file (p.move pb sp) addr
    (room.move ch) (by rw [sp]; exact high) (buf.later ch (by decide) (by decide))
    (by rw [eb,ea]; exact count)
  refine ⟨t,pt,pb.encoded.join path,?_,ch.then delta,packet,?_,(keep 6 (by decide)).trans addr,head,cx⟩
  · intro r off
    have ne := (show ∀ r : Reg, r ∉ ([0,1,2,3,6] : List Reg) →
      r ∉ ([0,1,2] : List Reg) ∧ r ≠ 3 ∧ r ≠ 6 by decide) r off
    rw [keep r ne.1,eb,ea]
    simp only [setReg,ne.2.1,ne.2.2,↓reduceIte]
  · rw [keep 3 (by decide),eb,ea]
    change (word32 (j-5) - word32 d.length).setWidth 64 = _
    rw [show word32 (j-5) - word32 d.length = word32 (j-5-d.length) from
      BitVec.ofNat_sub_ofNat_of_le _ _ under fit, widen32 (by omega), Nat.sub_sub]

end JobChannel.Controller
