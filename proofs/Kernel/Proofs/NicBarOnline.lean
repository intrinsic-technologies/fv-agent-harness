import Kernel.Proofs.NicBarObserved
import Kernel.Proofs.RunServiceHandoff
import Kernel.Proofs.ConsoleRunController

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.World Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Statement
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j d u p h c a sample branch start : Nat} {q : IoQueue}

theorem sampleHardware (rx : RunService.Active e sig b 0 [] sample x)
    (tx : x.nic.dev.tx = some q) (sq : q.sqBase.isSome) (admin : x.nic.dev.adminHead = 11)
    (off : Draining x) (clean : x.nic.dev.ctrl.failed = false)
    (space : x.nic.dev.ctrl.credits = x.nic.dev.ctrl.produced + 16)
    (link : x.nic.dev.ctrl.link = true) : DmaRun.Hardware x.nic.dev := by
  obtain ⟨_,run⟩ := rx
  exact ⟨q,_,tx,run.ring.queue,sq,rfl,rfl,admin,run.enabled.2,off.off,off.groups,
    .inl ⟨space,link⟩,clean⟩

variable [Kernel.Proofs.NetworkConfig]

theorem quietNoDoorbell (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig (NicExec.Quiet w e sig) i x j y) :
    Span e sig (RunService.NoDoorbell e sig) i x j y := by
  have run := path.fold (fun k a => a.nic.cfg.dma = c6iMetalLayout.nicDma ∧
    Span e sig (RunService.NoDoorbell e sig) i x k a) ⟨dma,.zero _ _⟩
    (fun _ _ _ _ prev edge chk => ⟨by rw [chk.tracked.cfg,prev.1],
      prev.2.snoc edge ⟨.quiet chk prev.1,chk.tracked.quiet.2.2⟩⟩)
  exact run.2

theorem sampleSpan {pc : Addr} {op : Form} {o : StepObs}
    (load : NicAdmin.LoadWitness w e sig pc op sample x z o)
    (path : Span e sig (NicExec.Quiet w e sig) (sample+1) z i y) :
    Span e sig (RunService.NoDoorbell e sig) sample x i y := by
  have quiet := load.tracked.quiet.2.2
  have pre : RunService.Preserves e sig sample x z o :=
    .ofNic load.before.cpu.world quiet load.retired (.refl _)
  exact ((Span.zero _ _).snoc load.edge ⟨pre,quiet⟩).trans (quietNoDoorbell load.after.dma path)

theorem flagNoDoorbell (pub : NicExec.FlagResult w e sig 0x209407 0x209411 1 i x j y)
    (ready : Live.Ready w e x) : Span e sig (RunService.NoDoorbell e sig) i x j y := by
  obtain ⟨k,r,o,rfl,path,_,_,edge,wr⟩ := pub.last
  have pauses := quietNoDoorbell ready.dma (path.map fun _ _ _ _ _ irq => irq.quiet)
  have quiet := wr.tracked.quiet.2.2
  refine pauses.snoc edge ⟨.ofNic wr.before.cpu.world quiet wr.retired
    ((NicExec.flagKeep _ _).mono ?_),quiet⟩
  exact fun _ hp hit => NicExec.flagAway wr.before.cpu.world hit hp

theorem observedOnline (hb : Booted pin w e b)
    (rx : RunService.Active e sig b 0 [] sample (traceWith e sig b sample))
    (prior : EgressRun.BeforeTx e sig b sample (traceWith e sig b sample))
    (tx : (traceWith e sig b sample).nic.dev.tx = some q) (sq : q.sqBase.isSome)
    (admin : (traceWith e sig b sample).nic.dev.adminHead = 11)
    (history : EventHistory (traceWith e sig b) (obsWith e sig b) start sample)
    (link : LinkThrough (traceWith e sig b) (obsWith e sig b) start u p h)
    (consume : Consumed (traceWith e sig b) c p)
    (ack : Acknowledged (traceWith e sig b) (obsWith e sig b) a h)
    (off : DisabledAt (traceWith e sig b) (obsWith e sig b) d sample)
    (empty : (traceWith e sig b sample).nic.dev.ctrl.produced = h)
    (credit : (traceWith e sig b sample).nic.dev.ctrl.credits = h+16)
    (clean : (traceWith e sig b sample).nic.dev.ctrl.failed = false)
    (load : EmptySample (traceWith e sig b) sample h)
    (test : EmptyBranch (traceWith e sig b) branch h)
    (uc : u < c) (ca : c < a) (as' : a < sample) (sb : sample < branch) (bi : branch < i)
    (path : Span e sig (RunService.NoDoorbell e sig) sample (traceWith e sig b sample) i x)
    (ready : Live.Ready w e x) (zero : FlagZero (traceWith e sig b) i)
    (pub : NicExec.FlagResult w e sig 0x209407 0x209411 1 i x j y) :
    RunService.Initialized e sig b j y ∧
      Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) j true := by
  obtain ⟨observation,pending⟩ := observed history link consume ack off empty credit clean
    load test uc ca as' sb bi prior.cover
      (path.map fun _ _ _ _ _ step => ⟨step.2,step.1.register⟩) ready zero pub
  have alive := (link.sample history empty).2 sample (by omega) (Nat.le_refl _)
  have paid := credit.trans (congrArg (· + 16) empty.symm)
  have hw := sampleHardware rx tx sq admin off.now clean paid alive
  have init : RunService.Initialized e sig b sample (traceWith e sig b sample) :=
    ⟨rx,prior,hw,off.now.idle.read,off.now.idle.admin,off.now.budget⟩
  have out := init.through hb (path.trans (flagNoDoorbell pub ready))
  refine ⟨out,Console.from_controller ?_ (fun _ => ⟨?_,?_,observation,pending,?_⟩)⟩
  · rw [out.tx.state]
    exact UInt32.toBitVec_inj.mp pub.flag
  · rw [out.tx.state]
    exact out.hardware
  · rw [out.tx.state]
    exact ⟨out.read,out.admin,out.tx.idle.1,out.tx.idle.2.1⟩
  · rw [out.tx.state]
    exact out.active.aenq

end Kernel.Proofs.Direct.NicBar
