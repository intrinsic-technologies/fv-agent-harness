import Kernel.Proofs.AssemblyQueueStart

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.EgressRun (TxIndices)
open Kernel.Proofs.Direct.RunService (GuardedCpu QuietCpu Scheduled DriverWord QuietDevice)
open RunGuardCold.Fresh (FreshKeepW)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000

variable [Kernel.Proofs.NetworkConfig]

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j : Nat} {K : Check} {i : Fin 16} {t : BusCpu} {o : StepObs}

def AdminLive (x : PlatformState) : Prop :=
  x.nic.dev.adminHead = 11 ∧ x.nic.dev.ctrl.failed = false

def LiveQueueCut (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop :=
  QueueCut e sig b k x ∧ (¬ Tx.nicOffline KernelLinkMap.pinned x → AdminLive x)

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminLive.view (old : AdminLive x)
    (eq : DmaRun.adminView y.nic.dev = DmaRun.adminView x.nic.dev) : AdminLive y :=
  ⟨(congrArg Ena.Device.adminHead eq).trans old.1,
    (congrArg (fun d => d.ctrl.failed) eq).trans old.2⟩

theorem AdminLive.data (old : AdminLive x) (hb : Booted pin w e b)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (idle : DmaRun.Idle (traceWith e sig b) (obsWith e sig b) k)
    (path : Span e sig DmaRun.KernelData k x j y) : AdminLive y :=
  old.view (idle.through hb actual cov path).2

omit [Kernel.Proofs.NetworkConfig] in
theorem AdminLive.silent (old : AdminLive x) (a : QuietDevice x.nic.dev)
    (_dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (edge : Edge e sig k x y o) (empty : o.mmioWrites = []) : AdminLive y := by
  have kept := quietPersistent a edge empty
  exact ⟨(congrArg Ena.Device.adminHead kept).trans old.1,
    (congrArg (fun d => d.ctrl.failed) kept).trans old.2⟩

theorem LiveQueueCut.first (hb : Booted pin w e b) (admin : TxAdminPath w e sig b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) :
    LiveQueueCut e sig b k (traceWith e sig b k) := by
  refine ⟨firstQueueOfAdmin hb admin first,?_⟩
  intro online
  obtain ⟨_,_,_,_,_,_,_,head,_,_,_,_,clean⟩ := firstHardware hb first online
  exact ⟨head,clean⟩

theorem LiveQueueCut.data (src : LiveQueueCut e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig DmaRun.KernelData k x j y)
    (down : Tx.nicOffline KernelLinkMap.pinned x → Tx.nicOffline KernelLinkMap.pinned y)
    (up : ¬ Tx.nicOffline KernelLinkMap.pinned y) : AdminLive y := by
  have online := mt down up
  obtain ⟨_,_,rank,_⟩ := src.1 online
  exact (src.2 online).data hb rank.actual rank.cover rank.idle path

theorem LiveQueueCut.quiet (src : LiveQueueCut e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig K k x j y) (step : ∀ {l a c o}, K l a c o → QuietCpu e sig l a c o)
    (driver : Frame DriverWord x.cpu.external y.cpu.external)
    (indices : Frame TxIndices x.cpu.external y.cpu.external) :
    LiveQueueCut e sig b j y := by
  refine ⟨src.1.quiet hb path step driver indices,src.data (j := j) hb ?_ ?_⟩
  · refine path.map ?_
    intro l a c o _ hit
    refine ⟨(step hit).priv,?_⟩
    rw [(step hit).empty]
    simp
  · exact fun off => (MacLog.flag_frame fun n => driver _ (.inr ⟨n,rfl⟩)).trans off

theorem LiveQueueCut.guarded (src : LiveQueueCut e sig b k x) (hb : Booted pin w e b)
    (sched : Scheduled e sig b k x)
    (path : Span e sig (GuardedCpu w e sig) k x j y)
    (rx : Frame RunService.CounterBytes x.cpu.external y.cpu.external)
    (tx : Frame TxIndices x.cpu.external y.cpu.external) :
    LiveQueueCut e sig b j y := by
  refine ⟨src.1.guarded hb sched path rx tx,
    src.data (j := j) hb ?_ (GuardedCpu.offlineSpan path sched.dma)⟩
  refine path.map ?_
  intro l a c o _ hit
  refine ⟨hit.priv,?_⟩
  rw [hit.empty]
  simp

theorem LiveQueueCut.retire (src : LiveQueueCut e sig b k x) (hb : Booted pin w e b)
    (sched : Scheduled e sig b k x) (ret : UserRun.Retired w e sig k x i t) :
    LiveQueueCut e sig b (k+1) (complete e (raiseSignal (sig k) x) t).1 := by
  refine ⟨src.1.retire hb sched ret,?_⟩
  intro up
  have fr := UserRun.stable hb.1 ret.writes ret.step sched.dma
    ((Service.bar_base _).trans (nic_addr hb.1).symm)
  have code : ∀ u : Fin 4, c6iMetalLayout.kernelCode.contains (MacLog.flagAddr u) := by decide
  have flags := MacLog.flag_frame fun u => fr _ (.inl (code u))
  have online : ¬ Tx.nicOffline KernelLinkMap.pinned x := fun off => up (flags.trans off)
  obtain ⟨_,_,_,managed⟩ := src.1 online
  exact (src.2 online).silent managed.toBetween.device sched.dma ret.step.retire
    (UserRun.mmio_empty hb.1 managed.armed.events ret.writes)

theorem LiveQueueCut.entry (src : LiveQueueCut e sig b k (traceWith e sig b k))
    (ent : PhysicalEntry ServiceVisits w e sig b k i) :
    LiveQueueCut e sig b (k+1) (traceWith e sig b (k+1)) := by
  obtain ⟨t,ret,eq⟩ := ent.tr.retirement
  have next := congrArg Prod.fst eq
  change traceWith e sig b (k+1) = (complete e (raiseSignal (sig k) (traceWith e sig b k)) t).1 at next
  rw [next]
  exact src.retire ent.here.boot ent.src.user.system.device.scheduled ret

theorem LiveQueueCut.fresh (src : LiveQueueCut e sig b k (traceWith e sig b k))
    (ent : PhysicalEntry ServiceVisits w e sig b k i)
    (path : Span e sig K (k+1) (traceWith e sig b (k+1)) j y)
    (step : ∀ {l a c o}, K l a c o → QuietCpu e sig l a c o)
    (fr : Frame (FreshKeepW i) (traceWith e sig b k).cpu.external y.cpu.external) :
    LiveQueueCut e sig b j y := by
  apply (src.entry ent).quiet ent.here.boot path step
  · intro p hp
    refine (FreshKeepW.driver fr p hp).trans (ent.log.frame p (.inl ?_)).symm
    have := hp.range
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    omega
  · intro p hp
    refine (QueueCut.freshIndices fr p hp).trans (ent.log.frame p (.inl ?_)).symm
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    unfold TxIndices Window at hp
    omega

end Kernel.Proofs.Direct.NetRun.DenialVisit
