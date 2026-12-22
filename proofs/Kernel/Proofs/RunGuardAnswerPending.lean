import Kernel.Proofs.NetRunPendingDenial
import Kernel.Proofs.RunGuardFaultRejectStart
import Kernel.Proofs.UserFaultSurvivorRestorePoint

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (PeerFrame)
open SlotModel.NetRun.Denial (Pending PendingKept PendingAll)
open SlotModel.Schedule (SameSlot FreshVisit RestartVisit mode_nat IdleOutside)
open SlotModel.SysTransition (FastResult AtBadExit)
open SlotModel.FaultDispatch (RestorePoint ExitStack idle_scan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z f g d c : PlatformState} {i v : Fin 16} {ret ip sp : Addr}
  {k l m q t cost total : Nat} {M N : Ram}

theorem pendingSaved (fr : Frame (RoleLoader.SavedRegion v) M N)
    (p : SlotModel.NetRun.Denial.Saved v M) : SlotModel.NetRun.Denial.Saved v N := by
  apply p.frame
  apply fr.mono
  intro a hp
  left
  rw [RoleLoader.proc_nat]
  rw [SlotModel.NetRun.Denial.rax_nat] at hp
  unfold Window at hp ⊢
  omega

theorem pendingContext (fr : Frame (RoleLoader.ContextRegion v) M N)
    (p : Pending v M) : Pending v N := by
  refine ⟨pendingSaved (fr.mono fun _ hp => .inl hp) p.1,(fr.load (n := 32) ?_).trans p.2⟩
  unfold Inside
  rw [mode_nat]
  refine ⟨by omega,by omega,fun a lo hi => .inr (.inr ?_)⟩
  rw [RoleLoader.proc_nat]
  unfold Window
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem reapPending {a : View} {code : BitVec 32} {u : PlatformState}
    (bad : AtBadExit i ret (view x) a) (mt : Matches a (view y))
    (entry : SlotModel.ProcessRun.OrphanEntry w e i 0x123ff00 0x200dc1 y z)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i code) u.cpu.external)
    (pop : Frame Inputs u.cpu.external d.cpu.external) :
    PendingKept i x.cpu.external d.cpu.external := by
  obtain ⟨_,released,clean⟩ := entry.cleanup
  obtain ⟨_,done,link⟩ := released.release
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have fr := rejectFrame bad mt
  have saved := done.frame stack
  have fixed := SlotModel.ProcessRun.Orphan.result_fixed z.cpu.external i code
  intro v ne _ pending
  refine pendingContext ?_ pending
  intro p hp
  obtain ⟨record,release,off,keep⟩ := survivorRegion ne hp
  have input := record.1.input
  exact ((mem.trans pop) p input).trans ((fixed p keep).trans
    ((clean.effect.frame p off).trans ((link.mem p input).trans
      ((saved p release).trans (fr p record)))))

theorem RejectedDecision.pending (out : RejectedDecision w e sig b i ret k x cost t z total l c) :
    PendingKept i x.cpu.external c.cpu.external :=
  fun _ ne _ h => pendingContext (out.context ne) h

theorem TrapFailure.pending (h : TrapFailure w e sig b x i ret l f m g)
    (s : TrapReaped w e sig i m g q d) : PendingKept i f.cpu.external d.cpu.external := by
  obtain ⟨_,_,_,u,sweep,_,_,mem,_,_,pop⟩ := s.history
  obtain ⟨_,bad,mt⟩ := h.out
  exact reapPending (u := u) bad mt.ordinary sweep.out mem pop

end Kernel.Proofs.Direct.RunGuardCold
