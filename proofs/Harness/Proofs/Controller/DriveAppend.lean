import Harness.Proofs.Controller.DriveSupply
import Harness.Proofs.Controller.AddConstant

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
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

structure Back (img : ByteArray) (s t : X86.State σ) (j : Nat) : Prop where
  point : Placed img t j
  route : CheckedTravel s t
  delta : Delta s t (stackPtr s).toNat
  sp : stackPtr t = stackPtr s
  regs : Kept s t

theorem Supply.available (src : Supply s x n raw)
    (ch : Binary.Change s a (stackPtr a).toNat (stackPtr s).toNat)
    (room : bottom.toNat ≤ (stackPtr a).toNat)
    (below : bottom.toNat ≤ (pushAddr a).toNat)
    (before : (stackPtr a).toNat ≤ (stackPtr s).toNat) :
    Available a x pos n raw := by
  intro fit
  have sep := src.safe
  have size := Nat.le_of_lt (stackPtr a).isLt
  refine ⟨(src.build _ fit).later ch ?_ size,?_⟩
  · exact sep.imp_left (fun h => Nat.le_trans h room)
  · rcases sep with l | ⟨r,b⟩
    · exact .inl (Nat.le_trans l below)
    · exact .inr ⟨Nat.le_trans before r,b⟩

variable [Separate σ] [StackModel σ]

theorem callAppend (p : FrameAt img s i 2 vs) (f : appendCode.found img)
    (enter : FrameAt img a 0x460 1 (pcAt j::vs)) (call : Compiled.Pushed s a 0x460 (pcAt j))
    (buf : Buffer s d) (arg : gpr s 7 = x) (len : dword s 6 = word32 n)
    (small : n < 2^32) (input : Supply s x n raw)
    (room : bottom.toNat + 16 ≤ (stackPtr s).toNat)
    (inside : internal (pcAt i).toNat := by decide) (low : (pcAt j).toNat < 0x100100000 := by decide)
    (dead : Compiled.incoming (pcAt j) = 0 := by kernel_rfl) :
    ∃ t, Back img s t j ∧ Appended a t d raw n ∧ Buffer a d := by
  obtain ⟨off,ch⟩ := down p call
  have free : bottom.toNat ≤ (stackPtr a).toNat := by omega
  have under : bottom.toNat ≤ (pushAddr a).toNat := by
    have positive : (8:Word) ≤ stackPtr a := by change 8 ≤ (stackPtr a).toNat; omega
    rw [pushAddr,BitVec.toNat_sub_of_le positive]
    change _ ≤ (stackPtr a).toNat-8
    omega
  have here := buf.later ch (Nat.le_trans (by decide : bufferEnd ≤ bottom.toNat) free)
    (Nat.le_of_lt (stackPtr a).isLt)
  obtain ⟨t,h⟩ := Controller.append f enter (Nat.lt_of_lt_of_le low p.wide) here
    ((call.keep 7 (by decide)).trans arg) ((call.keep.dword 6 (by decide)).trans len)
    small (input.available ch free under (by omega))
  have frame : Delta a t (stackPtr a).toNat :=
    ⟨h.delta,fun x l r => h.untouched x l (Nat.lt_of_lt_of_le r under)⟩
  have m := (Delta.stack ch free).then (frame.widen (by omega))
  have post := p.toPlaced.modified m.change (by decide) h.ready (h.rip.trans enter.bank.top)
  have sp := h.sp.trans (pushedOne p call).one
  exact ⟨t,⟨post,(CheckedTravel.step p.rip call.checked inside).join
      (.path (h.checked (by rw [post.rip]; exact dead))),m,sp,
    thenKept (singleKept call.keep) h.saved⟩,h,here⟩

end Writing

end JobChannel.Controller
