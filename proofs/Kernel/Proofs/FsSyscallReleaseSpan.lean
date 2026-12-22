import Kernel.Proofs.FsSyscallRelease
import Kernel.Proofs.FsSyscallAvoidTrap
import Kernel.Proofs.AssemblySliceCostRelease

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun (fd_low)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n : Ram}

theorem Retains.ofFiles (fr : Frame Kernel.Proofs.Registry.fileBytes m n) : Retains m n := by
  refine ⟨?_,Survivors.of_frame (fr.mono fun _ hp => .inr ⟨hp.1,hp.2⟩)⟩
  intro q f _
  have a := fd_nat q f
  have := q.isLt
  have := f.isLt
  have inside : Inside Kernel.Proofs.Registry.fileBytes (fdAddr lm q f) (32/8) :=
    ⟨by omega,by omega,fun p lo hi => .inl ⟨q,by unfold Window; omega⟩⟩
  have e32 : ramReadU32 n (fdAddr lm q f) = ramReadU32 m (fdAddr lm q f) := by
    apply UInt32.toNat_inj.mp
    rw [← read_dword n _ (by omega),← read_dword m _ (by omega),fr.load inside]
  exact ⟨by rw [fd_low,fd_low,e32],e32⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open FsRecovery.Close (Room Retains)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (ExitStack Resources)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

variable {i : Fin 16} {a ret : Addr} {x z : View}

theorem Released.retains (h : Released x i a ret z) (ha : ExitStack a) : Retains x.ram z.ram := by
  obtain ⟨y,hc,small,hd⟩ := h.trace
  have st := Room.next (n := 72) (exit_room ha)
  have b := exit_below ha
  have := ha.lo
  have := ha.hi
  have pre : Retains x.ram (closeRam x a) :=
    FsRecovery.Close.Retains.ofFiles ((close_frame ha x).mono fun p hp => by
      have := Registry.file_bounds hp
      unfold Window
      omega)
  have sweep : Retains (closeRam x a) y.ram := by
    have e := hc.effect
    exact e.retains st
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
  exact (pre.trans sweep).trans (FsRecovery.Close.Retains.ofFiles (dropped.trans walked))

end Kernel.Proofs.Direct.SlotModel.ProcessRun

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr lm)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (ExitStack Resources CleanupStep ControlledCleanup)
open Assembly.Slice (CheckedTick)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (AtCleanup releaseCost releasedRam)
open FsRecovery.Close (ReleaseP UsedAt Retains)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k t : Nat}
  {model b a c f : PlatformState} {s i : Fin 16} {o : StepObs} {ad ret : Addr}

variable [Kernel.Proofs.NetworkConfig]

theorem FaultDispatch.AvoidTrap.Step.release {U U' : Fin 4 → Prop} (sub : ∀ q, U' q → U q)
    (h : FaultDispatch.AvoidTrap.Step (ReleaseP U) w e sig t a f o) :
    Frame (ReleaseP U') a.cpu.external f.cpu.external ∧ Registry.PC.skip a ∧
      RunMac.BeforeStore e (raiseSignal (sig t) a) := by
  refine ⟨h.1.2.1.mono fun p hp => ?_,h.2,h.1.2.2⟩
  rcases hp with role | ⟨q,hq,win⟩
  · exact .inl role
  · exact .inr ⟨q,sub q hq,win⟩

end Kernel.Proofs.Direct.SlotModel
