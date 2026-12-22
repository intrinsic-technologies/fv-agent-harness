import Kernel.Proofs.FsSyscallReleaseSpan
import Kernel.Proofs.AssemblySliceCostRelease
import Kernel.Proofs.FsRunFileFields

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open FsRecovery.Close (Room)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (ExitStack)
local notation "lm" => KernelLinkMap.pinned

variable {i q : Fin 16} {a ret : Addr} {x z : View}

theorem Released.others (h : Released x i a ret z) (ha : ExitStack a) (ne : q ≠ i) (f : Fin 32) :
    ramReadU32 z.ram (Kernel.Spec.Guarantees.Transport.fdAddr lm q f) = ramReadU32 x.ram (Kernel.Spec.Guarantees.Transport.fdAddr lm q f) := by
  obtain ⟨y,hc,small,hd⟩ := h.trace
  have st := Room.next (n := 72) (exit_room ha)
  have b := exit_below ha
  have := ha.lo
  have := ha.hi
  have pre : Frame Kernel.Proofs.Registry.fileBytes x.ram (closeRam x a) :=
    (close_frame ha x).mono fun p hp => by
      have := Registry.file_bounds hp
      unfold Window
      omega
  have dropped : Frame Kernel.Proofs.Registry.fileBytes y.ram (dropCwd y.ram i a) := by
    apply (drop_frame (exit_room ha) small).mono
    intro p hp
    have fb := Registry.file_bounds hp
    refine ⟨?_,?_,?_⟩
    · intro win
      unfold Window at win
      rcases hp with ⟨q,fd⟩ | ⟨lo,hi⟩
      · have := q.isLt
        unfold Window at fd
        by_cases same : q.val = i.val
        · omega
        · have := i.isLt
          rcases Nat.lt_or_gt_of_ne same with lt | gt <;> omega
      · omega
    · unfold Window; omega
    · unfold Window; omega
  have walked : Frame Kernel.Proofs.Registry.fileBytes (dropCwd y.ram i a) z.ram := by
    apply (hd.effect.frame small (st.inode (by decide))).mono
    intro p hp
    have fb := Registry.file_bounds hp
    have p8 := (st.inode (by decide)).prev
    exact ⟨.inl (by omega),.inl fb.2⟩
  have e1 := (FsRun.SameChannels.of_files pre).fd q f
  have e2 := (FsRecovery.same_entry (hc.effect.other st ne f)).2
  have e3 := (FsRun.SameChannels.of_files (dropped.trans walked)).fd q f
  exact e3.symm.trans (e2.trans e1.symm)

end Kernel.Proofs.Direct.SlotModel.ProcessRun

namespace Kernel.Proofs.Direct.SlotModel
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (ExitStack)
local notation "lm" => KernelLinkMap.pinned

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {s i q : Fin 16} {a ret : Addr} {k j : Nat} {b c : PlatformState}

variable [Kernel.Proofs.NetworkConfig]

theorem ReleaseVisit.others (h : ReleaseVisit w e sig s i a ret k b j c) (ha : ExitStack a)
    (ne : q ≠ i) (f : Fin 32) :
    ramReadU32 c.cpu.external (Kernel.Spec.Guarantees.Transport.fdAddr lm q f) =
      ramReadU32 b.cpu.external (Kernel.Spec.Guarantees.Transport.fdAddr lm q f) := by
  obtain ⟨y,rel,mt⟩ := h.entry.release
  have kept := rel.others ha ne f
  have files : Frame Kernel.Proofs.Registry.fileBytes y.ram c.cpu.external :=
    mt.mem.mono fun _ hp => Kernel.Proofs.Registry.loading_input (.inr (.inl hp))
  exact ((FsRun.SameChannels.of_files files).fd q f).symm.trans kept

end Kernel.Proofs.Direct.SlotModel
