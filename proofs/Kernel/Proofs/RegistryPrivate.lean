import Kernel.Proofs.RegistryService
import Kernel.Proofs.EntryRestoreRepPlan
import Kernel.Proofs.UserRunPublic
import Kernel.Proofs.RegistryEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PageTable Direct
open Direct.EntryRestore.Rep
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {m n : Ram}
  {j : Wipe} {p : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem service_fixed (hw : valid w) (hp : serviceBytes p) : nicFixed w p := by
  rcases hp with (slot | ist) | role | file
  · exact slot_fixed hw slot
  · exact exception_fixed hw (.inr ist)
  · exact loader_fixed hw (.inr (.inl (.inl role)))
  · exact loader_fixed hw (.inr (.inl (.inr (.inl file))))

omit [Kernel.Proofs.NetworkConfig] in
theorem ServiceInput.stable (h : ServiceInput m) (hw : valid w)
    (f : Frame (Resume.StableByte w) m n) : ServiceInput n :=
  h.frame (f.mono fun _ hp => (service_fixed hw hp).1)

omit [Kernel.Proofs.NetworkConfig] in
theorem ServiceInput.page_backed (h : ServiceInput m) : Wipe.page.backed m :=
  fun a ha => h.memory.backed 0 a (UserRun.private_slot ha)

omit [Kernel.Proofs.NetworkConfig] in
theorem ServiceInput.across_private (h : ServiceInput m)
    (f : Frame (fun a => serviceBytes a ∧ ¬ privatePage.contains a) m n)
    (back : Wipe.page.backed n) : ServiceInput n := by
  have pt : Frame (SlotInit.pages 0) m n := by
    refine f.mono fun a ha => ?_
    have area : UserState.Protected a := .inl (UserState.pages_area 0 a ha)
    exact ⟨.inl (.inl (.inl area)),fun hit => area.off_write 0 (.inl (UserRun.private_slot hit))⟩
  have slot : UserRun.SlotBacked n 0 := by
    intro a ha
    by_cases mem : privatePage.contains a
    · exact back a mem
    · rw [f a ⟨.inl (.inl (.inr ⟨0,ha⟩)),mem⟩]
      exact h.memory.backed 0 a ha
  refine ⟨h.files.frame (f.mono ?_),h.memory.replace ((h.memory.toSlotMemory.tree 0).frame pt)
    slot (f.mono ?_),h.page.frame (by unfold UserMap.Small; decide) pt⟩
  · intro a ha
    refine ⟨.inr ha,fun hit => ?_⟩
    have := UserState.slot_high (UserRun.private_slot hit)
    have := loading_bounds (p := a) (ha.elim Or.inl (fun hf => .inr (.inl hf)))
    omega
  · rintro a (outside | ist)
    · exact ⟨.inl (.inl outside.1),fun hit => outside.2.2 (UserRun.private_slot hit)⟩
    · refine ⟨.inl (.inr ist),fun hit => ?_⟩
      have := UserState.slot_high (UserRun.private_slot hit)
      unfold Window at ist
      omega

theorem ServiceInput.wipe (h : ServiceInput b.cpu.external) (post : Wipe.Exit w e j b c) :
    ServiceInput c.cpu.external := by
  have hw := post.ready.cpu.world
  cases j
  · exact h.across_private (post.keep.mono fun _ hp => ⟨hp.2,(service_fixed hw hp.1).1⟩)
      post.backed
  · apply h.frame
    refine post.keep.mono fun a ha => ⟨fun hit => ?_,(service_fixed hw ha).1⟩
    rw [Wipe.boot_area] at hit
    rcases ha with mem | cells
    · have := boot_bounds mem
      omega
    · have := loading_bounds (p := a) (cells.elim Or.inl (fun hf => .inr (.inl hf)))
      omega

end Kernel.Proofs.Registry
