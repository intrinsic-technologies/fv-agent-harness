import Kernel.Proofs.ProcessRingsPipeAlloc

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.DescriptorPhysical
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRecovery.Close (UsedAt)
open SlotModel.SysTransition
open Kernel.Proofs.Direct.NetRun.DenialVisit (rowFileBytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option autoImplicit false

def PipeAllocQuiet : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {l t : Nat} {U : Fin 4 → Prop},
    valid w → CoveredPrefix e sig b l →
    (∀ r, UsedAt (traceWith e sig b l).cpu.external r → U r) →
    Span e sig (BodyTick U w e sig b) l (traceWith e sig b l) t (traceWith e sig b t) →
    BodyTick U w e sig b t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
    ∀ k n, k+n = t → (traceWith e sig b k).cpu.CPL = 3 →
      ∀ p, ProcessView.Rings.live (traceWith e sig b) k p (n+1) →
        ProcessRings.Quiet (traceWith e sig b) t p

theorem pipeAllocQuiet : PipeAllocQuiet := by
  intro w e sig b l t U hw cv used span tick k n eq user p live
  apply quiet_of_row
  rcases tick with body | reply
  · rcases body.2 with ⟨P,_,release,leaf⟩ | tame
    · have le := span.fold (fun i _ => l ≤ i) (Nat.le_refl l)
        (fun _ _ _ _ h _ _ => Nat.le.step h)
      have lt : k < t := by
        apply Nat.lt_of_not_ge
        intro h
        rw [show k = t by omega,leaf.1.1.kernel.priv.1] at user
        exact absurd user (by decide)
      have before : k < l := by
        apply Nat.lt_of_not_ge
        intro ge
        have prior := (span.traced rfl cv).2.2 k ge lt
        rcases prior.phys with ⟨_,s⟩ | ⟨_,_,code,_⟩
        · rw [s.1.1.kernel.priv.1] at user
          exact absurd user (by decide)
        · rw [(CodeCheck.control code).1.priv.1] at user
          exact absurd user (by decide)
      have active := used_of_live live before (by omega)
      exact leaf.1.1.frame.mono fun q row =>
        .inl (release q (.inr ⟨p,used p active,.inr row⟩))
    · obtain ⟨_,_,code,_⟩ := tame.down
      have fr := trap_keep (CodeCheck.control code).1 hw
        (fun q v mem hp => (CodeCheck.check code).1.1.1.1 q v mem (.inl hp))
      exact fr.mono fun _ row => BootRows.park ⟨p,row⟩
  · exact reply.1.1.frame.mono fun q row =>
      .inl (.inl (kept_files q (rowFileBytes ⟨p,row⟩)))

end Kernel.Proofs.Direct.RunGuardCold.Fresh.DescriptorPhysical
