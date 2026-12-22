import Harness.Proofs.Controller.SlotImage
import Harness.Proofs.Controller.SlotCopy
import Harness.Proofs.Controller.ReadRoute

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

variable {p q : Cpu a pages} {data : Bytes}

theorem inputSeparated (sp : stackPtr p = driveSP - 8)
    (lo : 0x100002000 ≤ v.toNat) (hi : v.toNat+n ≤ 0x100348000) :
    Virtual.Separate p v n := by
  constructor
  · intro i lt x hx eq
    obtain ⟨j,rfl⟩ := (mem_codeRange_iff ..).mp hx
    change bump v i = bump (pcAt imageOffset) j.val at eq
    have clash := congrArg BitVec.toNat eq
    have stop : (pcAt imageOffset).toNat+CoreTransfer.code.length ≤ 0x100002000 := by decide
    rw [regionOffset v n (by omega) lt,regionOffset _ _ (by omega) j.isLt] at clash
    have := j.isLt
    omega
  · intro i lt x hx j hj eq
    have clash := congrArg BitVec.toNat eq
    rw [regionOffset v n (by omega) lt] at clash
    have bounds : 0x100348000 ≤ x.toNat ∧ x.toNat+8 ≤ 2^64 := by
      rcases hx with rfl | rfl
      · rw [pushAddr,sp]; decide
      · rw [sp]; decide
    rw [regionOffset x 8 bounds.2 hj] at clash
    omega

theorem readCopy (call : Invocation img q p i j [] .reply v data)
    (sp : stackPtr q = driveSP)
    (lo : 0x100002000 ≤ v.toNat) (hi : v.toNat+data.length ≤ 0x100348000)
    (rs : List Signal) :
    ∃ z, Session p .reply v p [] data rs z := by
  have stack : stackPtr p = driveSP - 8 := by rw [call.call.sp,pushAddr,sp]
  apply session (call.checked rs).plain call.caller
  · rw [List.length_nil,Nat.zero_add]
    exact lowSpan (by omega) hi
  · rw [List.length_nil,Nat.zero_add]
    exact fun _ => inputSeparated stack lo hi

end JobChannel.Controller.Slot2
