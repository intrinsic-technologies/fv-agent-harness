import Kernel.Proofs.ProcessPipeVectorReached
import Kernel.Proofs.UserStateRegion
import Kernel.Proofs.ProcessPipeVectorPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition (StoresAvoid trap_bar writeBootFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i v : Fin 16} {C : Prop} {a c : PlatformState} {j l : Nat}
  {J : Addr → UInt8 → Prop} {idle : Bool}

theorem userFrame (hw : valid w)
    (path : Span e sig (HighCert.TrapSecure NoDev J w e sig) j a l c)
    (safe : ∀ p b, J p b → ¬ (c6iMetalLayout.slotRange v).contains p)
    (boot : Frame BootPT.area a.cpu.external c.cpu.external) :
    Frame (UserState.Reads v) a.cpu.external c.cpu.external := by
  have rest : Frame (fun p => (c6iMetalLayout.slotRange v).contains p ∨ Descriptors.Area p)
      a.cpu.external c.cpu.external := by
    refine path.fold (fun _ y => Frame
      (fun p => (c6iMetalLayout.slotRange v).contains p ∨ Descriptors.Area p)
      a.cpu.external y.cpu.external) (.refl _) ?_
    intro t y z o pre _ step
    have avoid : StoresAvoid (c6iMetalLayout.slotRange v).contains e sig t y := by
      intro p b mem hp
      have := UserState.slot_high hp
      exact safe p b (step.journal mem (fun ws => by have := ws.bounds; omega)
        (by rw [InterruptFrame.inside]; omega)) hp
    obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays avoid
    have slot := fr.trans (device_frame_on step.edge ret step.dma (trap_bar step)
      fun _ hp => UserState.Reads.off_nic (s := v) (.inl hp) hw)
    apply pre.trans
    rintro p (hp | hp)
    · exact slot p hp
    exact step.descriptors p hp
  rintro p (hp | hp | hp)
  · exact rest p (.inl hp)
  · exact boot p hp.1
  change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069 at hp
  exact rest p (.inr ⟨hp.1,by omega⟩)

theorem readFrames (hw : valid w)
    (path : Span e sig (SegCheck w e sig C (UserCopy.Bulk.slotStores true i) j a) j a l c)
    (res : HighCert.TrapResult NoDev w e a
      (ReadvDoneS w (Schedule.retrySp idle - 376) 0x20858a (view a)) c)
    (ne : v ≠ i) : Frame (UserState.Reads v) a.cpu.external c.cpu.external := by
  have high := readvHighFrame (SysTransition.retrySp_cases idle) res
  refine userFrame hw (path.map fun _ _ _ _ _ hit => hit.1.1.1) ?_
    (high.mono fun _ hp => area_highV hp)
  rintro p _ ⟨_,own⟩ peer
  have sep := c6iMetalLayout_valid.slotsPairwiseDisjoint v i ne
  unfold PhysRange.disjoint at sep
  unfold PhysRange.contains at own peer
  omega

theorem writeFrames (hw : valid w)
    (path : Span e sig (SegCheck w e sig C (HighCopy.PoolLog w) j a) j a l c)
    (res : HighCert.TrapResult NoDev w e a
      (Writev.WritevDone w (Schedule.retrySp idle - 376) 0x20858a (view a)) c)
    (v : Fin 16) : Frame (UserState.Reads v) a.cpu.external c.cpu.external := by
  refine userFrame hw (path.map fun _ _ _ _ _ hit => hit.1.1.1) ?_
    (writeBootFrame (Writev.writevKeptFrame res))
  rintro p _ ⟨_,hi⟩ hp
  exact (Nat.not_lt_of_le (UserState.slot_high hp).1) hi

end Kernel.Proofs.Direct.SlotModel.VectorIO.Attributed
