import Kernel.Proofs.AssemblySliceFaultPeer
import Kernel.Proofs.UserFaultCleanupJoin
import Kernel.Proofs.ProcessRunExitFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (PeerImage PeerStatus)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes role_workspace)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (OrphanEntry ownsFp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {y z u f : PlatformState} {i v : Fin 16} {a ret : Addr} {code : BitVec 32}

theorem OrphanEntry.survivorFrame (ha : ExitStack a) (entry : OrphanEntry w e i a ret y z)
    (v : Fin 16) : Frame (SurvivorBytes v) y.cpu.external z.cpu.external := by
  obtain ⟨_,rel,clean⟩ := entry.cleanup
  obtain ⟨_,run,mt⟩ := rel.release
  refine Frame.trans ((run.frame ha).mono ?_)
    (Frame.trans (mt.mem.mono fun _ hp => hp.outside.1) ((clean.table ha).mono ?_))
  all_goals
    intro p hp
    have h' := hp.bounds
    unfold Window at h'
  · have := ha.lo
    have := ha.hi
    unfold ProcessRun.releaseFixed FsRecovery.Close.OutsideTable Window
    try simp only [BitVec.reduceToNat]
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  · unfold Window
    rw [UserMap.count_nat]
    omega

theorem exitLive (entry : OrphanEntry w e i a ret y z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external i code) u.cpu.external)
    (fr : Frame Inputs u.cpu.external f.cpu.external) (t : Fin 16) :
    Transport.live ProcessRun.lm f t ↔ t ≠ i ∧ Transport.live ProcessRun.lm y t := by
  have roles : Frame RoleBytes (ProcessRun.Orphan.result z.cpu.external i code) f.cpu.external :=
    (mem.trans fr).mono fun _ hp => .inl (role_workspace hp)
  refine (ProcessRun.Orphan.survivors roles t).trans (and_congr_right fun _ => ?_)
  exact (ProcessRun.Orphan.frame_live (c := z) entry.roles t).trans
    (ProcessRun.Orphan.frame_live (c := y) (.refl _) t).symm

theorem exitSurvivorFrame (ha : ExitStack a) (entry : OrphanEntry w e i a ret y z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external i code) u.cpu.external)
    (fr : Frame Inputs u.cpu.external f.cpu.external)
    (ne : v ≠ i) (live : Transport.live ProcessRun.lm y v) :
    Frame (SurvivorBytes v) y.cpu.external f.cpu.external := by
  have fz := OrphanEntry.survivorFrame ha entry v
  have st : ProcessRun.Orphan.state z.cpu.external v ≠ 3 := by
    rw [ProcessRun.Orphan.identity_state (t := v) (fz.mono fun _ hp => .inr hp)]
    rcases (ProcessRun.Orphan.frame_live (c := y) (.refl _) v).mp live with one | two
    · rw [one]; decide
    · rw [two]; decide
  exact fz.trans ((SurvivorBytes.orphans code ne st).trans
    ((mem.trans fr).mono fun _ hp => hp.outside.1))

theorem exitPeers (ha : ExitStack a) (entry : OrphanEntry w e i a ret y z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external i code) u.cpu.external)
    (fr : Frame Inputs u.cpu.external f.cpu.external)
    (peers : ∀ v, v ≠ i → Transport.live ProcessRun.lm y v →
      PeerImage y.cpu.external v ∧ PeerStatus y.cpu.external v) :
    ∀ v, Transport.live ProcessRun.lm f v →
      PeerImage f.cpu.external v ∧ PeerStatus f.cpu.external v := by
  intro v now
  obtain ⟨ne,live⟩ := (exitLive entry mem fr v).mp now
  obtain ⟨image,status⟩ := peers v ne live
  have sf := exitSurvivorFrame ha entry mem fr ne live
  exact ⟨SurvivorBytes.image sf image,SurvivorBytes.status sf status⟩

theorem exitOwner (ha : ExitStack a) (entry : OrphanEntry w e i a ret y z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external i code) u.cpu.external)
    (fr : Frame Inputs u.cpu.external f.cpu.external) :
    memLoad f.cpu.external 0x20d1f8 32 = afterOwner y.cpu.external i := by
  obtain ⟨c,rel,clean⟩ := entry.cleanup
  obtain ⟨_,run,mt⟩ := rel.release
  have ownIn : Inside Inputs 0x20d1f8 4 := SlotModel.fpuOwner.mono fun _ hp => hp.input
  have lo := ha.lo
  have hi := ha.hi
  have relIn : Inside (ProcessRun.releaseFixed i a) 0x20d1f8 4 := by
    unfold Inside
    refine ⟨by decide,by decide,fun p l h => ?_⟩
    try simp only [BitVec.reduceToNat] at l h
    have := i.isLt
    unfold ProcessRun.releaseFixed FsRecovery.Close.OutsideTable Window
    refine ⟨by omega,by omega,by omega,by omega⟩
  have orphIn : Inside (ProcessRun.Orphan.fixed i) 0x20d1f8 4 := by
    unfold Inside
    refine ⟨by decide,by decide,fun p l h => ?_⟩
    try simp only [BitVec.reduceToNat] at l h
    unfold ProcessRun.Orphan.fixed Window
    exact ⟨fun _ => by omega,by omega⟩
  have yc : memLoad c.cpu.external 0x20d1f8 32 = memLoad y.cpu.external 0x20d1f8 32 :=
    (mt.mem.load (n := 32) ownIn).trans ((run.frame ha).load (n := 32) relIn)
  have zc : afterOwner c.cpu.external i = afterOwner y.cpu.external i := by
    unfold afterOwner ownsFp
    rw [yc]
  refine (fr.load (n := 32) ownIn).trans ((mem.load (n := 32) ownIn).trans ?_)
  exact ((ProcessRun.Orphan.result_fixed z.cpu.external i code).load (n := 32) orphIn).trans
    (clean.fp.trans zc)

theorem exitOwnerNone (ha : ExitStack a) (entry : OrphanEntry w e i a ret y z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external i code) u.cpu.external)
    (fr : Frame Inputs u.cpu.external f.cpu.external)
    (owned : ownsFp y.cpu.external i = true) :
    memLoad f.cpu.external 0x20d1f8 32 = 0xffffffff := by
  rw [exitOwner ha entry mem fr]
  unfold afterOwner
  rw [owned]
  rfl

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
