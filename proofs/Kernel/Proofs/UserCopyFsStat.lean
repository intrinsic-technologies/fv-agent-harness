import Kernel.Proofs.UserCopyFsCalls
import Kernel.Proofs.VisitStatPathLocal
import Kernel.Proofs.VisitFstatLocal
import Kernel.Proofs.FamilyFilesDentsHandlerFilter

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx)
set_option autoImplicit false
set_option maxRecDepth 8192

variable {callerSlot : Fin 16} [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Addr → Prop}
  {n : Nat} {x : View} {Q : View → Prop}

theorem followSlotC {I : Resume.Post} {i : Nat} {b : PlatformState}
    (proof : ATrackUC (CopyGuard.Entry callerSlot) w C K D J n x Q) (safe : Protects w J)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, KernelPauseStep w e sig k a c o → StoresAvoid K e sig k a) :
    CopyGuard.Caller.SlotCost callerSlot e sig
      (WithRx (NanoTime.Sys.WithControl (KernelCode.Checked D J w e sig (TameCheck C K w e sig))))
      n i b (fun j c => I j c ∧ KernelResult D w e b Q c) :=
  proof.follow safe handler ready state same fr policy inv pause (CopyGuard.Caller.kernel handler)

end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept TickOf SegEnd EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep WithRx PhysKeep)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable [Kernel.Proofs.NetworkConfig]

variable {B : Check} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {base b a h c : PlatformState} {j k l t n nr : Nat} {i : Fin 16} {ip : Addr}
    {x y : View} {Q : View → Prop} {R : Resume.Post} {o : StepObs}

theorem copy32TrackU {proc va stride ret : Addr} (a : Copy32 proc va stride ret (view c))
    (caller : proc = Transport.proc KernelLinkMap.pinned i)
    (ctx : CopyContext w e i c) (target : ret.toNat < 2^30) :
    ∃ n, HighCert.ATrackUS (CopyGuard.Entry i) w (i ≠ 0) PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (n+1) (view c) (Copy32Result i va ret (view c)) := by
  have hw := ctx.ready.world
  obtain ⟨n,run⟩ :=
    StackCopy.UserCopy.Bulk.callerOutS
      hw (view c).ram i va 32
  refine ⟨n,?_⟩
  have low := copy32Low ctx.resident.tree ctx.resident.backed ctx.resident.present
  have src : Direct.UserCopy.Bulk.user (!true) (view c) = 0x123fed8 := by
    simp [Direct.UserCopy.Bulk.user,a.src]
  apply HighCert.ATrackUS.journal_outside
  refine run (a.request caller ctx.resident.layout target) ?_ ?_ id (fun _ => copy32Service)
    SysTransition.phys_kstack (fun _ hp => hp.lt32) copy32Free (fun _ _ => low.offKey hw) a.outside
  · intro _ _
    rw [src]
    exact low.buffers (fun _ => False) true
  · intro _ _
    exact low.journal fun _ _ _ hit => ⟨rfl,hit⟩

theorem copy32TrackUC {proc va stride ret : Addr} (a : Copy32 proc va stride ret (view c))
    (caller : proc = Transport.proc KernelLinkMap.pinned i)
    (ctx : CopyContext w e i c) (target : ret.toNat < 2^30) :
    ∃ n, HighCert.ATrackUC (CopyGuard.Entry i) w (i ≠ 0) PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (n+1) (view c) (Copy32Result i va ret (view c)) := by
  obtain ⟨n,track⟩ := copy32TrackU a caller ctx target
  exact ⟨n,track.toC⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

-- The replayed trackS and track proofs bind the configuration in different positions.
theorem DentsCopy.trackU {w : InitialWorld} {e : PlatformEnv} {i : Fin 16} {c : PlatformState}
    {rs : Direct.ProcessRun.Regs} {m : Ram} {n : BitVec 16} {j : Nat} [Kernel.Proofs.NetworkConfig]
    (a : DentsCopy rs m n j (view c)) (bound : j ≤ 56)
    (caller : rs[7] = Transport.proc KernelLinkMap.pinned i) (ctx : CopyContext w e i c) :
    ∃ cost, HighCert.ATrackUS (CopyGuard.Entry i) w (i ≠ 0) SysTransition.PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (cost+1) (view c) (DentsResult i rs[2] j (view c)) := by
  have hw := ctx.ready.world
  obtain ⟨cost,run⟩ :=
    StackCopy.UserCopy.Bulk.callerOutS hw (view c).ram i rs[2]
      (BitVec.ofNat 64 (72*j))
  refine ⟨cost,?_⟩
  have low := dentsLow bound ctx.resident.tree ctx.resident.backed ctx.resident.present
  have src : Direct.UserCopy.Bulk.user (!true) (view c) = 0x629980 := by
    simp [Direct.UserCopy.Bulk.user,a.src]
  have outside : StackCopy.RxOutAt (view c).regs[2] := by
    rw [a.src]
    unfold StackCopy.RxOutAt
    decide
  apply HighCert.ATrackUS.journal_outside
  refine run (a.request caller ctx.resident.layout) ?_ ?_ id ?_
    SysTransition.phys_kstack (fun _ hp => hp.lt32) ?_ (fun _ _ => low.offKey hw) outside
  · intro _ _
    rw [src]
    exact low.buffers (fun _ => False) true
  · intro _ _
    exact low.journal fun _ _ _ hit => ⟨rfl,hit⟩
  · intro _ t ht hit
    have hi := (dentsByte bound t ht).2
    have lo := (UserState.slot_high hit).1
    omega
  · intro t ht
    obtain ⟨lo,hi⟩ := dentsByte bound t ht
    exact SysTransition.PhysKeep.not_buffer lo hi

theorem DentsCopy.trackUC [Kernel.Proofs.NetworkConfig]
    {w : InitialWorld} {e : PlatformEnv} {i : Fin 16} {c : PlatformState}
    {rs : Direct.ProcessRun.Regs} {m : Ram} {n : BitVec 16} {j : Nat}
    (a : DentsCopy rs m n j (view c)) (bound : j ≤ 56)
    (caller : rs[7] = Transport.proc KernelLinkMap.pinned i) (ctx : CopyContext w e i c) :
    ∃ cost, HighCert.ATrackUC (CopyGuard.Entry i) w (i ≠ 0) SysTransition.PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (cost+1) (view c) (DentsResult i rs[2] j (view c)) := by
  obtain ⟨n,track⟩ := a.trackU bound caller ctx
  exact ⟨n,track.toC⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

fs_handler [
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackC.follow => Kernel.Proofs.Direct.SlotModel.HighCert.followSlotC,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Copy32.track => Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.copy32TrackUC,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsCopy.track => Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsCopy.trackUC,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.statResolveS => Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.statResolveU,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.copy32TrackS => Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.copy32TrackU,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsCopy.trackS => Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsCopy.trackU
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.vStatBodyL
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit.fstatBodyF
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.dentsBodyF
