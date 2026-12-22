import Harness.Proofs.Controller.RequestCalls
import Harness.Proofs.Controller.Clear
import Harness.Proofs.Controller.ListenSites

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
variable [DataModel σ] {pipe : Harness.Pipe} {rs : List Signal} {out : Harness.Transfer} {z : Stop σ}
variable [Separate σ] {ed : Edition} {m : Stop σ}

theorem rollback (f : sendCode.found img) (p : FrameAt img s 0x12c 2 vs)
    (buf : Buffer s (d++raw)) (count : gpr s 15 = word d.length) :
    ∃ t, FrameAt img t 0x133 2 vs ∧ Compiled.Step s t ∧ gpr t = gpr s ∧
      Binary.Change s t usedAddr.toNat (usedAddr.toNat+4) ∧ Buffer t d := by
  obtain ⟨t,w⟩ := at12c (p.site f) buf.write
  have n := buf.size
  rw [List.length_append] at n
  have len : dword s 15 = word32 d.length := by
    rw [dword,count,shrink32 (by unfold maxRequest at n; omega)]
  rw [len] at w
  have ch := w.change
  have low : d.length ≤ maxRequest := by omega
  refine ⟨t,p.bss w (by decide) (by decide),w.checked,w.regs,ch,low,?_,?_,
    ch.read buf.read,ch.write buf.write,buf.room.move ch⟩
  · exact aboveBytes ch (by decide) (Nat.le_trans (Nat.add_le_add_left low _) buf.room.bound)
      buf.bytes.head
  · rw [w.mem]
    exact memLoad_memStore_of_accessible _ _ (by decide) (by decide) _ w.access.mem w.access.low

theorem readHeader [StackModel σ] [UniqueCells σ] (f : Text img ed) (p : FrameAt img s 0x133 2 vs)
    (data : Bytes) (size : data.length = 5) :
    ∃ t a, Dispatch img s t a 0x141 0x146 vs .reply headerAddr data := by
  obtain ⟨b,hb,eb⟩ := at133 (Compiled.start (p.site f.send))
  obtain ⟨c,hc,ec⟩ := at135 hb
  obtain ⟨t,ht,et⟩ := at13c hc
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [et,ec,eb]; rfl
  have pt := p.move ht sp
  obtain ⟨a,pa,call⟩ := invoke141 f.send pt
  refine ⟨t,a,ht,sp,?_,invoke f.transfer pt pa call (by decide) (by unfold TrapPc; decide) ?_
    (by intro h; contradiction)⟩
  · intro r ok
    have ne := (show ∀ r ∈ preserved, r ≠ 2 ∧ r ≠ 6 ∧ r ≠ 7 by decide) r ok
    rw [et,ec,eb]; simp only [setReg,ne.1,ne.2.1,ne.2.2,↓reduceIte]
  · refine ⟨?_,?_,?_,?_⟩
    · rw [dword,et,ec,eb,BitVec.xor_self]; rfl
    · rw [et,ec]; rfl
    · rw [dword,et,size]; rfl
    · rw [size]; decide

end JobChannel.Controller
