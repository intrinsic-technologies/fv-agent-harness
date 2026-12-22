import Kernel.Proofs.EgressRunRank
import Kernel.Proofs.RunServiceRecorded
import Kernel.Proofs.RunServiceManaged

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunService (Managed DriverWord GuardedCpu QuietCpu Scheduled)
open Kernel.Proofs.Direct.EgressRun (Ranked TxIndices)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def QueueCut (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop :=
  ¬ Tx.nicOffline KernelLinkMap.pinned x →
    ∃ p h, Ranked e sig b p k x ∧ Managed e sig b h k x

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k j : Nat} {K : Check} {i : Fin 16} {t : BusCpu}

theorem QueueCut.quiet (src : QueueCut e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig K k x j y) (step : ∀ {l a c o}, K l a c o → QuietCpu e sig l a c o)
    (driver : Frame DriverWord x.cpu.external y.cpu.external)
    (indices : Frame TxIndices x.cpu.external y.cpu.external) :
    QueueCut e sig b j y := by
  intro up
  have flags := MacLog.flag_frame fun n => driver _ (.inr ⟨n,rfl⟩)
  obtain ⟨p,h,rank,managed⟩ := src fun off => up (flags.trans off)
  have idle := rank.toIdleRank.throughQuiet hb path managed.receiver (fun s =>
    ⟨(step s).priv,(step s).empty,(step s).cpu,(step s).register⟩)
  exact ⟨p,h,⟨idle.1,rank.words.frame indices⟩,managed.quiet hb rank.cover path step driver⟩

theorem QueueCut.retire (src : QueueCut e sig b k x) (hb : Booted pin w e b)
    (sched : Scheduled e sig b k x) (ret : UserRun.Retired w e sig k x i t) :
    QueueCut e sig b (k+1) (complete e (raiseSignal (sig k) x) t).1 := by
  intro up
  have fr := UserRun.stable hb.1 ret.writes ret.step sched.dma
    ((Service.bar_base _).trans (nic_addr hb.1).symm)
  have code : ∀ u : Fin 4, c6iMetalLayout.kernelCode.contains (MacLog.flagAddr u) := by decide
  have flags := MacLog.flag_frame fun u => fr _ (.inl (code u))
  obtain ⟨p,h,rank,managed⟩ := src fun off => up (flags.trans off)
  exact ⟨p,h,(rank.user hb managed.toBetween ret).1,managed.retire hb ret⟩

theorem QueueCut.guarded (src : QueueCut e sig b k x) (hb : Booted pin w e b)
    (sched : Scheduled e sig b k x)
    (path : Span e sig (GuardedCpu w e sig) k x j y)
    (rx : Frame RunService.CounterBytes x.cpu.external y.cpu.external)
    (tx : Frame TxIndices x.cpu.external y.cpu.external) :
    QueueCut e sig b j y := by
  intro up
  have down := GuardedCpu.offlineSpan path sched.dma
  obtain ⟨p,h,rank,m⟩ := src fun off => up (down off)
  have idle := rank.toIdleRank.throughQuiet hb path m.receiver
    (fun s => ⟨s.priv,s.empty,s.cpu,s.register⟩)
  have marked := m.toMarked.through hb rank.cover path (fun s => ⟨s.priv,s.empty,s.cpu,s.register⟩) rx down
  exact ⟨p,h,⟨idle.1,rank.words.frame tx⟩,⟨marked,m.registered.through path fun s => s.register⟩⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
