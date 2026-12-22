import Kernel.Proofs.HighCopyIngressNetRxLocal
import Kernel.Proofs.EgressRunRank
import Kernel.Proofs.EgressRunPoll
import Kernel.Proofs.RunServiceManaged

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition (OutsideCall)
open Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Direct.NetRun.DenialVisit (PhysicalEntry ServiceVisits)
open Direct.Schedule (OutsideTF)
open Direct.EgressRun (Ranked TxIndices CqCpu)
open Direct.RunService (Managed AcqSafe CpuDma)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c y : PlatformState} {k j l h p : Nat} {ip q : Addr} {o : StepObs}
  {pkt : RxCompletion} {live : List RxCompletion}

theorem rxKeepTxIndices (hp : TxIndices q) : RxKeep q := by
  unfold TxIndices Window at hp
  refine ⟨SlotModel.Workspace.input (.inl (by omega)),?_,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [tf0]
    omega
  · unfold rxScratch
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem RxBellTick.dma (s : RxBellTick w e sig b h pkt live k a c o) :
    CpuDma e sig k a := by
  cases s with
  | issue _ _ _ _ done =>
    exact ⟨_,done.ram,RunService.store_dma _ (by decide) _⟩
  | enter _ t => exact .enter t.enterReplays t.trip.delivery
  | leave _ t => exact .noStores t.leaveReplays t.trip.restore.stores

theorem RxSite.completions (hw : valid w) (s : RxSite w e sig b j k a c o) :
    CqCpu e sig k a ∧ AcqSafe e sig k a c o := by
  have events := (s.events hw).passive
  have safe (dma : CpuDma e sig k a) : CqCpu e sig k a ∧ AcqSafe e sig k a c o := by
    refine ⟨.dma dma,fun u hu => .inr (events u hu),?_⟩
    obtain ⟨m,ret,fr⟩ := dma
    exact ⟨m,ret,fr.mono DmaRun.acq_dma⟩
  rcases s with pre|leaf|load|⟨_,_,_,_,_,_,filter⟩|⟨_,_,_,_,_,_,copy⟩|sq|⟨_,_,_,bell⟩
  · exact safe (Prefix.passive (b := b) hw pre).1.cpu
  · exact safe (rxLeafProgress hw leaf).guarded.cpu
  · exact safe load.passive.guarded.cpu
  · exact safe (filter.progress hw).guarded.cpu
  · exact safe (copy.guarded hw).cpu
  · have track := sq.secure.kernel.trace
    exact ⟨.inputs track (fun p _ hp => sqInput p hp),.inputs track (fun p _ hp => sqInput p hp)⟩
  · exact safe bell.dma

theorem RxCallExit.callSpan (out : RxCallExit w e sig b j ip l y) :
    Span e sig (RxCallTick w e sig b j) (j+1) (traceWith e sig b (j+1)) l y := by
  obtain ⟨i,a,pre,_,_,_,_,_,x,_,_,_,_,_,_,_,_,_,_,_,route⟩ := out.route
  refine (pre.map (Q := RxCallTick w e sig b j) fun _ _ _ _ _ tick => .inl tick).trans ?_
  rcases route with ⟨_,tail,_⟩|⟨_,tail,_⟩
  · exact tail.map fun _ _ _ _ _ tick => .inr (.inl tick)
  · exact tail.map fun _ _ _ _ _ tick => .inr (.inr ⟨x,tick⟩)

theorem RxCallExit.preserveRank (out : RxCallExit w e sig b j ip l y)
    (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (rank : Ranked e sig b p j (traceWith e sig b j))
    (old : Managed e sig b h j (traceWith e sig b j)) :
    Ranked e sig b p l y ∧ ∃ r, Managed e sig b r l y := by
  have hb := ent.here.boot
  have start : Ranked e sig b p (j+1) (traceWith e sig b (j+1)) ∧
      Managed e sig b h (j+1) (traceWith e sig b (j+1)) := by
    obtain ⟨t,ret,eq⟩ := ent.tr.retirement
    have next := congrArg Prod.fst eq
    change traceWith e sig b (j+1) = (complete e (raiseSignal (sig j) (traceWith e sig b j)) t).1 at next
    rw [next]
    exact ⟨(rank.user hb old.toMarked.toBetween ret).1,old.retire hb ret⟩
  have path := out.callSpan
  have quiet := start.2.toMarked.toBetween.device
  have clear : RxIdle (traceWith e sig b (j+1)).nic.dev :=
    ⟨⟨quiet.pending,by intro _ hit; rw [quiet.tail] at hit; contradiction⟩,
      quiet.read,quiet.admin,quiet.groups⟩
  have guarded := rxServiceSpan hb.1 path clear start.2.receiver
  have idle := (start.1.toIdleRank.through hb guarded (fun _ _ tick =>
    ⟨(RxCallTick.words hb.1 tick.1).priv.1,(RxSite.events hb.1 (RxCallTick.site tick.1)).passive,
      (RxSite.completions hb.1 (RxCallTick.site tick.1)).1,tick.2⟩)).1
  have marks := start.2.toMarked.keep (guarded.map fun _ _ _ _ _ tick =>
    ⟨(RxSite.completions hb.1 (RxCallTick.site tick.1)).2,tick.2.targets⟩)
  have reg := start.2.registered.through path fun tick => RxSite.register hb.1 (RxCallTick.site tick)
  obtain ⟨r,res⟩ := out.resident start.2.toMarked.toBetween.toResident
  exact ⟨⟨idle,rank.words.frame (out.frame.mono fun _ hp => rxKeepTxIndices hp)⟩,
    r,⟨⟨res,idle.idle,idle.slot.tail,idle.slot.pending⟩,marks⟩,reg⟩

theorem RxRestExit.issuing (out : RxRestExit w e sig b j ip l y)
    (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (start : ¬ Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b j) → ∃ p h,
      Ranked e sig b p j (traceWith e sig b j) ∧ Managed e sig b h j (traceWith e sig b j)) :
    ¬ Tx.nicOffline KernelLinkMap.pinned y → ∃ p h, Ranked e sig b p l y ∧ Managed e sig b h l y := by
  intro up
  have same := MacLog.flag_frame (m := (traceWith e sig b j).cpu.external) (r := y.cpu.external)
    (fun u => out.frame _ (rxKeepFlag u))
  obtain ⟨p,_,rank,managed⟩ := start fun down => up (same.trans down)
  obtain ⟨fin,r,now⟩ := out.toRxCallExit.preserveRank ent rank managed
  exact ⟨p,r,fin,now⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
