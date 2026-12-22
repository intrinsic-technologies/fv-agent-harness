import Harness.Proofs.Controller.Invocation
import Harness.Proofs.Controller.OfferSites
import Harness.Proofs.Controller.Envelope
import Harness.Proofs.Controller.MainStack
import Harness.Proofs.Broker.WriteFrame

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
variable {ed : Edition} [Separate σ] [StackModel σ] [UniqueCells σ]

structure Dispatch (img : ByteArray) (s t a : X86.State σ) (i j : Nat)
    (vs : List Word) (pipe : Harness.Pipe) (x : Word) (data : Bytes) : Prop where
  setup : Compiled.Cursor sendCode s t i
  same : stackPtr t = stackPtr s
  kept : Kept s t
  invocation : Invocation img t a i j vs pipe x data

theorem offerHeaderRCX (f : Text img ed) (p : FrameAt img s 0xe4 2 vs)
    (room : headerEnd + 16 ≤ (stackPtr s).toNat)
    (addr : gpr s 6 = headerAddr)
    (head : Resident s.external headerAddr (Harness.Frame.request data).header) :
    ∃ t a, Dispatch img s t a 0xee 0xf3 vs .request headerAddr
      (Harness.Frame.request data).header ∧ gpr a 1 = gpr s 1 := by
  obtain ⟨b,hb,eb⟩ := ate4 (Compiled.start (p.site f.send))
  obtain ⟨t,ht,et⟩ := ate9 hb
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [et,eb]; rfl
  have pt := p.move ht sp
  obtain ⟨a,pa,call⟩ := invokeee f.send pt
  refine ⟨t,a,⟨ht,sp,?_,invoke f.transfer pt pa call (by decide) (by unfold TrapPc; decide) ?_ ?_⟩,?_⟩
  · intro r ok
    have ne := (show ∀ r ∈ preserved, r ≠ 2 ∧ r ≠ 6 ∧ r ≠ 7 by decide) r ok
    rw [et,eb]; simp only [setReg,ne.1,ne.2.2,↓reduceIte]
  · refine ⟨?_,?_,?_,?_⟩
    · rw [dword,et,eb]; rfl
    · rw [et,eb]; exact addr
    · rw [dword,et]; rfl
    · exact (by decide : 5 < 2^32)
  · intro _
    rw [ht.mem,sp]
    exact ⟨head,room⟩
  · rw [call.keep 1 (by decide),et,eb]; rfl

theorem offerHeader (f : Text img ed) (p : FrameAt img s 0xe4 2 vs)
    (room : headerEnd + 16 ≤ (stackPtr s).toNat)
    (addr : gpr s 6 = headerAddr)
    (head : Resident s.external headerAddr (Harness.Frame.request data).header) :
    ∃ t a, Dispatch img s t a 0xee 0xf3 vs .request headerAddr
      (Harness.Frame.request data).header := by
  obtain ⟨t,a,dispatch,_⟩ := offerHeaderRCX f p room addr head
  exact ⟨t,a,dispatch⟩

theorem offerBody (f : Text img ed) (p : FrameAt img s 0x110 2 vs)
    (buf : Buffer s data) (count : gpr s 14 = word data.length) :
    ∃ t a, Dispatch img s t a 0x11f 0x124 vs .request requestAddr data := by
  obtain ⟨b,hb,eb⟩ := at110 (Compiled.start (p.site f.send))
  obtain ⟨c,hc,ec⟩ := at115 hb
  obtain ⟨t,ht,et⟩ := at11c hc
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [et,ec,eb]; rfl
  have pt := p.move ht sp
  obtain ⟨a,pa,call⟩ := invoke11f f.send pt
  have bound := buf.size
  have small : data.length < 2^32 := by unfold maxRequest at bound; omega
  refine ⟨t,a,ht,sp,?_,invoke f.transfer pt pa call (by decide) (by unfold TrapPc; decide) ?_ ?_⟩
  · intro r ok
    have ne := (show ∀ r ∈ preserved, r ≠ 2 ∧ r ≠ 6 ∧ r ≠ 7 by decide) r ok
    rw [et,ec,eb]; simp only [setReg,ne.1,ne.2.1,ne.2.2,↓reduceIte]
  · refine ⟨?_,?_,?_,small⟩
    · rw [dword,et,ec,eb]; rfl
    · rw [et,ec]; rfl
    · have len : dword c 14 = word32 data.length := by
        rw [dword,ec,eb]; exact (congrArg (BitVec.setWidth 32) count).trans (shrink32 small)
      rw [dword,et,len]
      exact low32 _
  · intro _
    rw [ht.mem,sp]
    have space : requestAddr.toNat+maxRequest+16 ≤ floor := by decide
    have low := p.bank.free.low
    exact ⟨buf.bytes,by omega⟩

end JobChannel.Controller
