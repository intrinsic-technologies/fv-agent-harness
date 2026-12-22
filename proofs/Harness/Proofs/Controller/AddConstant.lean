import Harness.Proofs.Controller.Prologue
import Harness.Proofs.Controller.Prompt
import Harness.Proofs.Controller.Append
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
variable {ed : Edition}
variable [DataModel σ] [StackModel σ] [Separate σ]

structure Added (img : ByteArray) (s t : X86.State σ) (j : Nat)
    (vs : List Word) (d raw : Bytes) : Prop where
  point : FrameAt img t j 2 vs
  path : Walk s t
  sp : stackPtr t = stackPtr s
  saved : Kept s t
  delta : Binary.Change s t usedAddr.toNat (stackPtr s).toNat
  arg : Buffer t (d++raw)
  value : gpr t 0 = 1

theorem addConstantChecked (f : appendCode.found img) (p : FrameAt img s i 2 vs)
    (low : (pcAt j).toNat < 0x100100000)
    (enter : FrameAt img a 0x460 1 (pcAt j::vs)) (call : Compiled.Pushed s a 0x460 (pcAt j))
    (buf : Buffer s d) (arg : gpr s 7 = x) (len : dword s 6 = word32 raw.length)
    (ne : x ≠ 0) (data : ByteSource s x raw) (below : x.toNat + raw.length ≤ seenAddr.toNat)
    (fit : d.length+raw.length ≤ maxRequest) :
    ∃ t, Added img s t j vs d raw ∧
      (Compiled.incoming (pcAt j) = 0 → Compiled.Sequence s t) := by
  have depth := pushedOne p call
  have initial := buf.later depth.delta (by decide) (by decide)
  have frag := (readyFragment data ne below buf.size).later depth.delta
    (.inl (Nat.le_trans below (by decide))) (by decide)
  have src : gpr a 7 = x := (call.keep 7 (by decide)).trans arg
  have size : dword a 6 = word32 raw.length := (call.keep.dword 6 (by decide)).trans len
  have small : raw.length < 2^32 := by unfold maxRequest at fit; omega
  have save : seenAddr.toNat ≤ (pushAddr a).toNat := by
    have lo : floor+8 ≤ (stackPtr a).toNat := enter.bank.free.1
    have ok : (8 : Word) ≤ stackPtr a := by change 8 ≤ (stackPtr a).toNat; omega
    rw [pushAddr,BitVec.toNat_sub_of_le ok]
    apply Nat.le_trans (by decide : seenAddr.toNat ≤ floor)
    change floor ≤ (stackPtr a).toNat-8
    omega
  obtain ⟨t,h⟩ := append f enter (Nat.lt_of_lt_of_le low p.wide) initial src size small
    (raw := raw) (fun _ => ⟨frag,.inl (Nat.le_trans below save)⟩)
  have result := h.buffer initial
  have ok := h.value.result
  rw [after,ite_eq_left fit] at result
  rw [success,ite_eq_left fit] at ok
  have sp := h.sp.trans depth.one
  have le : (stackPtr a).toNat ≤ (stackPtr s).toNat := by
    have := depth.rsp
    omega
  have ch := (depth.delta.expand (by decide : usedAddr.toNat ≤ floor) (Nat.le_refl _)).then
    (h.delta.expand (Nat.le_refl _) le)
  have point := p.updated ch (by decide) (Nat.le_refl _) h.ready (h.rip.trans enter.bank.top) sp
  refine ⟨t,⟨point,depth.path.join h.path.path,sp,thenKept (singleKept call.keep) h.saved,
    ch,result,ok⟩,?_⟩
  intro dead
  exact .cons call.checked (h.checked (by rw [point.rip]; exact dead)).sequence

end JobChannel.Controller
