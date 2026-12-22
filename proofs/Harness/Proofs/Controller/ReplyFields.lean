import Harness.Proofs.Controller.ReplyCode
import Harness.Proofs.Controller.Index
import Harness.Proofs.Broker.Decode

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

structure ReplyHead where
  tag : UInt8
  size : Nat
  small : size < 2^32

def ReplyHead.bytes (r : ReplyHead) := r.tag :: le32 r.size

def ReplyHead.failure (r : ReplyHead) := r.tag = 0x12 ∧ r.size = 0

def ReplyHead.accept (r : ReplyHead) := r.tag = 0x11 ∧ JobChannel.fits replyMax r.size

section
omit [Bindings] translation events [MemoryModel σ]
variable {m : σ}

theorem ReplyHead.length (r : ReplyHead) : r.bytes.length = 5 := rfl

theorem ReplyHead.ofBytes (h : d.length = 5) : ∃ r : ReplyHead, d = r.bytes := by
  match d with
  | [tag,a,b,c,d] =>
    have small : read32 a b c d < 2^32 := by
      have ha := a.toNat_lt
      have hb := b.toNat_lt
      have hc := c.toNat_lt
      have hd := d.toNat_lt
      unfold read32
      omega
    exact ⟨⟨tag,_,small⟩,by simp only [ReplyHead.bytes,le32_read32]⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at h

theorem ReplyHead.decode (r : ReplyHead) (h : Resident m x r.bytes) :
    memLoad m x 8 = r.tag.toBitVec ∧ memLoad m (bump x 1) 32 = word32 r.size := by
  have tag := resident8 h 0 (by rw [r.length]; decide)
  rw [bump_zero] at tag
  have src : Resident m x ([r.tag] ++ le32 r.size) := h
  have payload : Resident m (bump x 1) (le32 r.size) := src.tail
  have n := resident32 (x := r.size.toUInt8) (y := (r.size/256).toUInt8)
    (z := (r.size/65536).toUInt8) (w := (r.size/16777216).toUInt8) (xs := []) payload
  refine ⟨tag,BitVec.eq_of_toNat_eq ?_⟩
  rw [n,le32_exact r.small,natWord32 r.small]

theorem replyBound (h : n < 2^32) :
    ((word n + (-0x100001#64)).setWidth 32).toNat < 0xfff00000 ↔
      ¬ JobChannel.fits replyMax n := by
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,natWord (by omega),
    show (-0x100001#64).toNat = 18446744073708503039 by decide]
  unfold JobChannel.fits replyMax
  omega

end

end JobChannel.Controller
