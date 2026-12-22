import Harness.Proofs.ProcessResultsDecimalTransfer

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Decimal
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word natWord)

theorem remaining {off : Nat} (small : off ≤ 16384) :
    (if !decide ((0x4001 : Word).toNat ≤ (word off + 1).toNat)
       then ~~~(word off) + 0x4001 else (0 : Word)) = word (16384 - off) := by
  rw [Controller.successor,natWord (by omega),show (0x4001 : Word).toNat = 16385 by rfl]
  by_cases full : off = 16384
  · subst off
    decide
  · rw [decide_eq_false (by omega),ite_eq_left (by rfl)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_not,natWord (by omega),
      show (0x4001 : Word).toNat = 16385 by rfl,natWord (by omega)]
    omega

theorem fits {xs bs : Bytes} (bound : xs.length + bs.length ≤ 16384) :
    (clipped xs bs).length = bs.length := by
  rw [length_eq]
  unfold used
  omega

theorem over {xs bs : Bytes} (bound : 16384 < xs.length + bs.length) :
    (clipped xs bs).length = 16384 - used xs := by
  rw [length_eq]
  unfold used
  omega

theorem capacity {xs bs : Bytes} (pos : 0 < bs.length) (size : bs.length ≤ 20) :
    (!decide ((word (16384 - used xs)).toNat < (word bs.length).toNat)) =
      decide (xs.length + bs.length ≤ 16384) := by
  rw [natWord (by omega),natWord (by omega)]
  unfold used
  by_cases cut : 16384 - min xs.length 16384 < bs.length
  · rw [decide_eq_true cut,decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false cut,decide_eq_true (by omega)]; rfl

theorem zero (xs bs : Bytes) :
    word (clipped xs bs).length = 0 ↔ (clipped xs bs).length = 0 := by
  have len := length_eq xs bs
  constructor
  · intro eq
    have val := congrArg BitVec.toNat eq
    rw [natWord (by omega)] at val
    exact val
  · intro eq; rw [eq]; rfl

theorem Marked.same {s a t : CPU} {xs bs : Bytes} (m : Marked s a xs bs)
    (eq : t.external = a.external) : Marked s t xs bs := by
  refine ⟨by rw [eq]; exact m.frame,fun h => eq.trans (m.fits h),?_⟩
  intro h
  rw [eq]
  exact m.over h

theorem Marked.base {s a : CPU} {xs bs : Bytes} (m : Marked s a xs bs) (old : Accum s xs) :
    memLoad a.external 0x10000c000 64 = replyBufferAddr := by
  have p : (0x10000c000 : Word).toNat = 0x10000c000 := rfl
  have f : (0x10000c018 : Word).toNat = 0x10000c018 := rfl
  rw [m.frame.load _ _ (by decide) (by unfold SpanAt; intros; omega),old.descriptor.ptr]

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
