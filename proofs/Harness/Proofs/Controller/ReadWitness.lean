import Harness.Proofs.Controller.ReadSpec
import Harness.Proofs.Controller.SlotResult
import Harness.Spec.Channel.Harness.AtomicBlocks

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.Controller.Slot2
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open scoped JobChannel.Broker.Linked.Binary.Slot3
variable {a : Home} {live : Present} {m : Slot a live}
  {s t u origin : Cpu a live} {img : ByteArray} {i j n : Nat} {x v : Word} {b d : Bytes}

open _root_.JobChannel.Harness.Traffic.Atomic
variable {r : ReplyHead} {data : Bytes}

def copyBlocks (bs : List Bytes) : List Signal := bs.map fun b => .reply (word b.length)

theorem wholeBlocks (bs : List Bytes) (good : ∀ b ∈ bs, Good b) :
    Harness.transfer bs.flatten ((copyBlocks bs).map Signal.outcome) =
      ⟨bs.flatten,[],.complete,[]⟩ := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨size,more⟩ := List.forall_mem_cons.mp good
    have block : 0 < b.length ∧ b.length ≤ 4096 := size
    have signed : (word b.length).toInt = (b.length : Int) := by
      rw [BitVec.toInt_eq_toNat_cond,natWord (by omega),ite_eq_left (by omega)]
    have ok : 0 < (b.length : Int) ∧ (b.length : Int).toNat ≤ Harness.count (b ++ bs.flatten) := by
      simp only [Harness.count,Harness.chunkMax,List.length_append,Int.toNat_natCast]
      omega
    have nonempty : (b ++ bs.flatten).isEmpty ≠ true := by
      rw [ne_eq,List.isEmpty_iff_length_eq_zero,List.length_append]; omega
    change Harness.transfer (b ++ bs.flatten)
      ((Signal.reply (word b.length)).outcome :: (copyBlocks bs).map Signal.outcome) = _
    rw [Signal.outcome,Harness.transfer,ite_eq_right nonempty,signed,ite_eq_left ok]
    simp only [Int.toNat_natCast,List.take_left,List.drop_left,ih more,List.flatten_cons]

end JobChannel.Controller.Slot2
