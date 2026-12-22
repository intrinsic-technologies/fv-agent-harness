import Harness.Proofs.Broker.SlotModel

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.Broker.Linked.Binary.Slot3
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open Harness.Proofs.KernelSupport.PagingFixture (platform)
variable {a : Home} {live : Present} {m : Slot a live}
  {s t u : Cpu a live} {img : ByteArray} {i j n : Nat} {x v : Word} {b : Bytes}

theorem patch (span : Span live v.toNat b.length)
    (update : t.external = virtual a live (place a s.external.ram v b))
    (same : fixedPart t = fixedPart s) (ready : ReadyToStep s) :
    Change s t v.toNat (v.toNat+b.length) ∧ Resident t.external v b ∧ ReadyToStep t := by
  have frame : Within a v.toNat b.length s.external.ram t.external.ram := by
    rw [update]
    exact placement a s.external.ram v b
  have bytes : Resident t.external v b := by rw [update]; exact placed_bytes span _ _
  have src : Ok s := ready.model
  refine ⟨⟨?_,?_⟩,bytes,ready.of_fixedPart_model same
    (src.fixed same (src.holes.preserved (frame.tables span)))⟩
  · intro ty x n allowed
    have old : Usable s.external x n := allowed
    refine ⟨old.1,?_⟩
    intro i hi
    change (PhysicalMemory.read t.external (bump x i)).isSome = true
    by_cases hit : ∃ j < b.length, bump v j = bump x i
    · obtain ⟨j,lt,eq⟩ := hit
      rw [← eq,bytes j lt]; rfl
    · have keep : PhysicalMemory.read t.external (bump x i) =
          PhysicalMemory.read s.external (bump x i) :=
        frame.other span (fun j lt eq => hit ⟨j,lt,eq⟩)
      rw [keep]
      exact old.2 i hi
  · intro y outside
    apply frame.other span
    intro i lt eq
    have address := congrArg BitVec.toNat eq
    rw [advanced span (by omega)] at address
    omega

end JobChannel.Broker.Linked.Binary.Slot3
