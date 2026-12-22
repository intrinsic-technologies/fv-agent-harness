import Kernel.Proofs.NicAdminMacCopySEntry
import Kernel.Proofs.SysTransitionSlotEdgeGuard
import Kernel.Proofs.SysTransitionParkPhysical
import Kernel.Proofs.FamilyFilesStatStages
import Kernel.Proofs.NicAdminGetcwdSubReplied
import Kernel.Proofs.NicAdminGetcwdRootBad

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

theorem copyContext (ctx : CopyContext w e i a) (s : SegEnd w e sig b k a t c)
    (fr : Frame KeepRec a.cpu.external c.cpu.external) : CopyContext w e i c := by
  have tables : Frame BootPT.area a.cpu.external c.cpu.external :=
    fr.mono fun _ hp => .inl ⟨Direct.Inputs.tables hp,.inr (.inr (.inl hp))⟩
  have layout : Frame Direct.UserMap.layoutArea a.cpu.external c.cpu.external := by
    apply fr.mono
    intro p hp
    unfold Direct.UserMap.layoutArea Window at hp
    exact .inl ⟨.inr (.inr (.inl (by unfold inData; omega))),.inl (by omega)⟩
  refine ⟨⟨s.ready,?_,fun p hp => s.backing p (ctx.ready.aperture p hp)⟩,
    ctx.resident.layout.frame layout,ctx.resident.tree.frame (tables.mono (UserState.pages_area i)),
    fun p hp => s.backing p (ctx.resident.backed p hp),s.ready.present⟩
  rw [s.kept.root]
  exact ctx.ready.root.frame s.kept.tables

omit [Kernel.Proofs.NetworkConfig] in
theorem sourceBounds (bound : np.toNat ≤ 0xff) (j : Nat) (hj : j < (0x100 - np : Addr).toNat) :
    0x629300 ≤ ((np + 0x629300 : Addr) + bump j).toNat ∧
      ((np + 0x629300 : Addr) + bump j).toNat < 0x629400 := by
  rw [lenNat np bound] at hj
  rw [srcByte np bound j hj]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem sourceOff (bound : np.toNat ≤ 0xff) (j : Nat) (hj : j < (0x100 - np : Addr).toNat) :
    ¬ HighCert.ServicePage.contains ((np + 0x629300 : Addr) + bump j) := by
  intro hit
  have lo := (UserState.slot_high (s := 0) hit).1
  have := sourceBounds bound j hj
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem sourceFree (bound : np.toNat ≤ 0xff) (j : Nat) (hj : j < (0x100 - np : Addr).toNat) :
    ¬ PhysKeep ((np + 0x629300 : Addr) + bump j) := by
  intro hit
  have := sourceBounds bound j hj
  rcases hit.nat with h | h | ⟨q,_,h⟩ | h | h <;> omega

abbrev CopyPost (i : Fin 16) (rs : Direct.ProcessRun.Regs) (np : Addr) (x : View) :=
  Direct.UserCopy.Bulk.Result true i rs[6] (np + 0x629300) (0x100 - np) 0x123fe60 0x204ff2 x

theorem copyTrack (ctx : CopyContext w e i a) (slot : i ≠ 0) (h : GetcwdCopyAt rs np (view a))
    (proc : rs[7] = Transport.proc KernelLinkMap.pinned i) :
    ∃ n, HighCert.ATrackS w True PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) (n+1) (view a) (CopyPost i rs np (view a)) := by
  have hw := ctx.ready.world
  obtain ⟨n,run⟩ := StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Bulk.copyOutEntry
    hw (view a).ram i rs[6] (0x100 - np)
  refine ⟨n,?_⟩
  have low := copyLowAt (x := view a) h.bound ctx.resident.tree ctx.resident.backed ctx.resident.present
  have src : Direct.UserCopy.Bulk.user (!true) (view a) = np + 0x629300 := by
    simp [Direct.UserCopy.Bulk.user,h.src]
  apply HighCert.ATrackS.journal_outside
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

abbrev CopyTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) :=
  CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig
    (WithRx (TameKcS True PhysKeep (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig))

theorem copyPlan (he : EnvValid c6iMetalLayout e)
    (ctx : CopyContext w e i a) (kc : KernelState a) (slot : i ≠ 0)
    (h : GetcwdCopyAt rs np (view a)) (proc : rs[7] = Transport.proc KernelLinkMap.pinned i) :
    ∃ n, Resume.PlanCost e sig (CopyTick w e sig i) (n+1) k a (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e a (CopyPost i rs np (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,track⟩ := copyTrack ctx slot h proc
  have code := SysTransition.ATrackS.trapCodeS (e := e) (sig := sig) track
  refine ⟨n,(SysTransition.followCodeXK (i := k) code (Trap.handler he)
    ctx.ready (.inl kc.segments) (.refl _) (.refl _)
    (UserCopy.Bulk.slotStores.protects ctx.ready.world true i) Direct.HighCert.Policy.none trivial
    (fun p => SysTransition.TameKcS.pause p fun _ hp => PhysKeep.nmi hp) kc.cs).weaken ?_⟩
  exact fun out => ⟨out.1.2,out.2⟩

end Kernel.Proofs.Direct.SlotModel.VisitGetcwd
