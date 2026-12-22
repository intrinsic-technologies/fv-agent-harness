import Kernel.Proofs.UserCopyFsRule
import Kernel.Proofs.VisitGetcwdFilter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VisitGetcwd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (KeepRec SegEnd)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (GetcwdCopyAt srcNat srcByte lenNat copyRequestAt copyLowAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (PhysKeep CodeCheck WithRx TameKcS)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (CopyContext)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {np : Addr} {rs : Direct.ProcessRun.Regs} {k t : Nat}

theorem copyTrackU (ctx : CopyContext w e i a) (slot : i ≠ 0) (h : GetcwdCopyAt rs np (view a))
    (proc : rs[7] = Transport.proc KernelLinkMap.pinned i) :
    ∃ n, HighCert.ATrackUS (CopyGuard.Entry i) w True PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (n+1) (view a) (CopyPost i rs np (view a)) := by
  have hw := ctx.ready.world
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.callerOutS
    hw (view a).ram i rs[6] (0x100 - np)
  refine ⟨n,?_⟩
  have low := copyLowAt (x := view a) h.bound ctx.resident.tree ctx.resident.backed ctx.resident.present
  have src : Direct.UserCopy.Bulk.user (!true) (view a) = np + 0x629300 := by
    simp [Direct.UserCopy.Bulk.user,h.src]
  apply HighCert.ATrackUS.journal_outside
  refine run (copyRequestAt h proc ctx.resident.layout) ?_ ?_ (fun _ => slot)
    (fun _ => sourceOff h.bound) SysTransition.phys_kstack (fun _ hp => hp.lt32)
    (sourceFree h.bound) (fun _ _ => low.offKey hw) ?_
  · intro _ _
    rw [src]
    exact low.buffers (fun _ => False) true
  · intro _ _
    exact low.journal fun _ _ _ hit => ⟨rfl,hit⟩
  · rw [h.src]
    exact SysTransition.rxOut_low (by rw [srcNat np h.bound]; have := h.bound; omega)

theorem copyPlanU (he : EnvValid c6iMetalLayout e)
    (ctx : CopyContext w e i a) (kc : KernelState a) (slot : i ≠ 0)
    (h : GetcwdCopyAt rs np (view a)) (proc : rs[7] = Transport.proc KernelLinkMap.pinned i) :
    ∃ n, CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (CopyTick w e sig i) (n+1) k a (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e a (CopyPost i rs np (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,track⟩ := copyTrackU ctx slot h proc
  have code := SysTransition.ATrackUS.trapCodeS (e := e) (sig := sig) track
  refine ⟨n,(SysTransition.followCodeUK (i := k) code (Trap.handler he)
    ctx.ready (.inl kc.segments) (.refl _) (.refl _)
    (UserCopy.Bulk.slotStores.protects ctx.ready.world true i) Direct.HighCert.Policy.none trivial
    (fun p => SysTransition.TameKcS.pause p fun _ hp => PhysKeep.nmi hp) kc.cs
    (CopyGuard.Caller.trap (Trap.handler he))).weaken ?_⟩
  exact fun out => ⟨out.1.2,out.2⟩

end Kernel.Proofs.Direct.SlotModel.VisitGetcwd

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

fs_handler [
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.copyPlan => Kernel.Proofs.Direct.SlotModel.VisitGetcwd.copyPlanU
] in
  Kernel.Proofs.Direct.SlotModel.VisitGetcwd.bodyFilter
