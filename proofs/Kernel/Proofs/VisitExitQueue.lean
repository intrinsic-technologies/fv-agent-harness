import Kernel.Proofs.VisitExitGroupLocal
import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.RunGuardPhysicalReapSaved
import Kernel.Proofs.UserFaultUnmapFrame
import Kernel.Proofs.RunServiceExit

namespace Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution
open Kernel.Proofs.Direct.UserMap (leaves count_nat)
open SlotModel.ProcessRun (OrphanEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z f : PlatformState} {i : Fin 16} {a ret p : Addr} {l n : Nat} {r : Ram}
  {code : BitVec 32}

def QueueWords (p : Addr) : Prop := 0x62a9d8 ≤ p.toNat ∧ p.toNat < 0x62a9ec

theorem QueueWords.input (hp : QueueWords p) : Inputs p := by
  unfold QueueWords at hp
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

theorem queueOffExit (ha : FaultDispatch.ExitStack a) (hp : QueueWords p) :
    FaultDispatch.OffExit i a p := by
  have := ha.lo
  have := ha.bottom
  have := count_nat i
  have := (SlotInit.bounds i 3 (by decide)).1
  have inp := QueueWords.input hp
  unfold QueueWords at hp
  refine ⟨inp,?_,?_,?_,?_,?_⟩
  all_goals
    try unfold leaves
    unfold Window
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem queueOrphan (ha : FaultDispatch.ExitStack a) (out : OrphanEntry w e i a ret x y)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result y.cpu.external i code) r) :
    Frame QueueWords x.cpu.external r := by
  obtain ⟨_,entry,clean⟩ := out.cleanup
  obtain ⟨_,rel,mt⟩ := entry.release
  refine Frame.trans ((rel.frame ha).mono ?_) (Frame.trans
    (mt.mem.mono fun _ hp => QueueWords.input hp) (Frame.trans
      (clean.effect.frame.mono fun _ hp => queueOffExit ha hp) (Frame.trans
        ((SlotModel.ProcessRun.Orphan.result_fixed _ i code).mono ?_)
        (mem.mono fun _ hp => QueueWords.input hp))))
  · intro q hp
    have := ha.lo
    have := i.isLt
    unfold QueueWords at hp
    unfold SlotModel.ProcessRun.releaseFixed SlotModel.FsRecovery.Close.OutsideTable Window
    exact ⟨by omega,by omega,by omega,by omega⟩
  intro q hp
  have := i.isLt
  unfold QueueWords at hp
  unfold SlotModel.ProcessRun.Orphan.fixed Window
  exact ⟨fun t => by have := t.isLt; omega,by omega⟩

theorem queueCutOrphan (src : QueueCut e sig b l x) (hb : Booted pin w e b)
    (path : Span e sig (RunService.GuardedCpu w e sig) l x n f)
    (ha : FaultDispatch.ExitStack a) (out : OrphanEntry w e i a ret x z)
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i code) f.cpu.external) :
    QueueCut e sig b n f := by
  have fr := queueOrphan ha out mem
  refine src.quiet hb path (fun s => s.toQuietCpu) (fr.mono fun _ hp => RunService.DriverWord.range hp) ?_
  apply fr.mono
  intro q hq
  unfold EgressRun.TxIndices Window at hq
  exact ⟨by omega,by omega⟩

theorem exitQueue : QueueRow (fun r _ _ _ => r = 25) Assembly.Slice.ExitStop := by
  intro w e sig b k i n ip entry call ok src
  obtain ⟨m,pos,plan⟩ := exitLocal entry call ok
  refine ⟨m,pos,plan.weaken ?_⟩
  rintro l y ⟨stop,tr,loc⟩
  refine ⟨stop,tr,loc,?_⟩
  obtain ⟨⟨_,_,_,_,_,ex⟩,_⟩ := stop
  exact src.fresh entry ex.history (fun s => (s.guarded entry.here.boot.1).toQuietCpu) (exitKeepW ex)

end Kernel.Proofs.Direct.SlotModel.ProcessExit.VisitExitGroup
