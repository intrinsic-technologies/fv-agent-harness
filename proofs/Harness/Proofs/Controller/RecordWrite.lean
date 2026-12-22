import Harness.Proofs.Controller.RecordResult
import Harness.Proofs.Controller.DispatchCalls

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

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes} {l : Label}

def InvokeRecord (img : ByteArray) (s : X86.State σ) (i j : Nat) : Prop :=
  FrameAt img s i 8 [] → ∃ a, FrameAt img a 0x840 7 [pcAt j] ∧ Compiled.Pushed s a 0x840 (pcAt j)

variable [StackModel σ] [Separate σ]

theorem writeRecord (p : At img s i driveSP) (f : Routines img ed) (r : Constants s ed)
    (enter : InvokeRecord img s i j) (buf : Buffer s d)
    (h : Entry s idx pos seen item) (arg : gpr s 7 = Parsing.field idx 0)
    (flag : dword s 6 = reserveFlag mode) (output : Output s mode out)
    (len : dword s 2 = word32 out.length)
    (inside : internal (pcAt i).toNat := by decide) (low : (pcAt j).toNat < 0x100100000 := by decide)
    (dead : Compiled.incoming (pcAt j) = 0 := by kernel_rfl) :
    ∃ t raw, ResultBytes mode item out raw ∧ Written img s t j d raw := by
  have frame := p.frame 8
  obtain ⟨a,pa,call⟩ := enter frame
  have sp : stackPtr a = recordSP+56 := by rw [call.sp,pushAddr,p.depth]; rfl
  have ch := (down frame call).2
  have delta := Delta.stack ch (by rw [sp]; decide)
  obtain ⟨b,start⟩ := enterRecord pa f.record (p.space.move ch) sp
  have before := delta.then (start.delta.widen (by rw [p.depth,sp]; decide))
  have here := buf.later ch (by rw [sp]; decide) (Nat.le_of_lt (stackPtr a).isLt)
  have ptr := start.rdi.trans ((call.keep 7 (by decide)).trans arg)
  have pass : dword b 6 = reserveFlag mode := by
    rw [dword,start.rsi]; exact (call.keep.dword 6 (by decide)).trans flag
  have count : dword b 2 = word32 out.length := by
    rw [dword,start.rdx]; exact (call.keep.dword 2 (by decide)).trans len
  obtain ⟨t,raw,info,done_⟩ := recordBody start.here f (r.move before) (start.buf here)
    (h.move before) ptr start.bp pass (output.move before) count start.previous low
  have path := ((CheckedTravel.step frame.rip call.checked inside).join start.route).join (done_.route dead)
  exact ⟨t,raw,info,⟨done_.point,path,before.then (by rw [p.depth]; exact done_.delta),
    done_.depth.trans p.depth.symm,thenKept (singleKept call.keep) done_.regs⟩,
    done_.value,done_.buf⟩

end Writing

end JobChannel.Controller
