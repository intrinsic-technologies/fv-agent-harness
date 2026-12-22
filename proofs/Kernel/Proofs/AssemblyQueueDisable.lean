import Kernel.Proofs.AssemblyBootFlag
import Kernel.Proofs.QueueBootDisableTx
import Kernel.Proofs.AssemblyQueueCommand
import Kernel.Proofs.NicBarDisableRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86 X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution
open NicAdmin.Submit
set_option autoImplicit false

def AdminCq (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Prop :=
  ∀ {s a ret : Addr} {h : Nat} {cmd : ByteArray} {i j : Nat} {x y : PlatformState},
    Call w e s a ret h cmd x → ReadyToSubmit h x →
    Signalled w e sig s a ret h cmd i x j y →
    BootCq e sig b i x → BootCq e sig b j y

end Kernel.Proofs.Direct.EgressRun

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open NicAdmin.Submit (ClearFrom ReadyToSubmit PollEdge)
open FlowCert (disableBytes)
open EgressRun (AdminCq BootCq)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d a : PlatformState} {start i j l k h : Nat} {up : Bool}

theorem Entered.cq (cmd : Entered w e sig b start h up i a k x)
    (hb : Booted pin w e b) (src : BootCq e sig b i a) : BootCq e sig b k x :=
  src.quiet hb (cmd.caller.path.map fun _ _ _ _ _ step => step.1.1)

structure QueueEdges (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop where
  bell : ∀ {x y : PlatformState} {k h : Nat} {up : Bool} {o : StepObs},
    Request x.nic.dev → RunService.Active e sig b 0 [] k x → EventState h up x →
    Edge e sig k x y o →
    retiredMemory e (raiseSignal (sig k) x) = some (NicAdmin.Submit.sentRam x 10) →
    o.mmioWrites = [⟨Reg.aqDb,11⟩] → AdminRegs x.nic.cfg x.cpu.external →
    NicAdmin.AqBytes (NicAdmin.Submit.sentRam x 10) 10 (NicAdmin.wire 10 disableBytes) →
    TxSame y.nic.dev x.nic.dev
  poll : ∀ {x y : PlatformState} {k h : Nat} {up : Bool} {o : StepObs},
    Request x.nic.dev → RunService.Active e sig b 0 [] k x →
    EventRing x.nic.dev x.cpu.external h up → Edge e sig k x y o → PollEdge w e sig k x y o →
    x.nic.dev.ctrl.adminTail = some 11 → AdminRegs x.nic.cfg x.cpu.external →
    NicAdmin.AqBytes x.cpu.external 10 (NicAdmin.wire 10 disableBytes) →
    TxSame y.nic.dev x.nic.dev

theorem Watch.queuePoll (pre : Watch e sig b start h up l z)
    (edges : QueueEdges w e sig b)
    (path : Span e sig (PC.protect (PollEdge w e sig)) l z j y) :
    TxSame y.nic.dev z.nic.dev := by
  refine (path.fold (fun k x => Watch e sig b start h up k x ∧ TxSame x.nic.dev z.nic.dev)
    ⟨pre,.refl _⟩ ?_).2
  intro k a c o prev edge step
  obtain ⟨here,eq⟩ := prev
  refine ⟨here.step edge step.1,TxSame.trans ?_ eq⟩
  rcases here.status with ⟨req,pending⟩ | ⟨ans,_⟩
  · exact edges.poll req here.rx here.ring edge step.1 pending here.regs here.bytes
  have dma := here.rx.scheduled.dma
  have state : EventState h up a := ⟨dma,ans.idle,here.ring,here.rx.aenq,here.rx.rxReady.toProgrammed⟩
  obtain ⟨m,ret,cpu⟩ := step.1.cpu
  obtain ⟨ctl,_⟩ := state.quiet edge ret step.1.pre.live.quiet.2.2 (cpu.mono fun _ hp => hp.writable dma)
  exact .ofPersistent ctl.same

theorem Entered.queueBell (cmd : Entered w e sig b start h up i a k x)
    (edges : QueueEdges w e sig b) (req : Request x.nic.dev)
    (admin : AdminRegs x.nic.cfg x.cpu.external) (aq : AqRun h up e sig k x l d)
    (sent : NicAdmin.Submit.Sent w e sig 10 disableBytes l d j y)
    (hb : Booted pin w e b) (quiet : Span e sig EgressRun.QuietTx k x l d) :
    TxSame y.nic.dev x.nic.dev ∧ Span e sig (RunIngress.BootCheck e sig) k x j y := by
  have posted := (cmd.rx.active.through aq.rx).1
  obtain ⟨n,z,o,rfl,f⟩ := sent.last
  have pauses := f.pauses.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ g => g.1
  obtain ⟨ctl,_⟩ := aq.state.throughQuiet pauses
  have here : RunService.Active e sig b 0 [] n z := by
    obtain ⟨live,run⟩ := posted
    obtain ⟨⟨tail,next⟩,_⟩ := run.follow pauses
    exact ⟨live ++ tail,next⟩
  have same := ctl.same.trans aq.same
  have bell := edges.bell (req.keep same) here ctl.state f.issued.edge f.retired f.event
    (ctl.admin (aq.admin admin)) f.wireBytes
  have prepared := cmd.rx.active.bootSpan hb cmd.history.tx aq.rx quiet
  have before := cmd.history.tx.span hb quiet
  have waited := posted.bootQuiet hb before pauses
  have atBell := before.span hb (pauses.map fun _ _ _ _ _ q => q.noTx)
  have safe := here.scheduled.disable f.issued.edge f.retired (req.keep same).head f.wireBytes
  refine ⟨bell.trans (.ofPersistent same),(prepared.trans waited).snoc f.issued.edge
    (here.bootStep atBell f.issued.edge safe ?_)⟩
  unfold EgressRun.QuietTx Tx.txDoorbellWrites
  rw [f.event]
  rfl

theorem Entered.launchTx (cmd : Entered w e sig b start h up i a k x)
    (edges : QueueEdges w e sig b) (hb : Booted pin w e b)
    (req : Request x.nic.dev) (admin : AdminRegs x.nic.cfg x.cpu.external)
    (events : AenqRegs x.nic.cfg x.cpu.external) (clear : ClearFrom 10 x.cpu.external) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 116 k x
      (fun j y => Launched w e sig b start h up k x j y ∧ TxSame y.nic.dev x.nic.dev ∧
        Span e sig (RunIngress.BootCheck e sig) k x j y) := by
  have ready : ReadyToSubmit 10 x :=
    ⟨cmd.paid.state.dma,cmd.paid.state.idle.admin,fun impossible => (Nat.lt_irrefl _ impossible).elim,
      ⟨cmd.paid.state.dma,cmd.paid.state.idle,cmd.paid.state.aenq,.inr cmd.paid.state.programmed⟩⟩
  apply (cmd.call.signalEvents (i := k) (sig := sig) hb.2.1 ready cmd.paid.state).weaken
  rintro j y ⟨out,l,c,d,path,bell,kept,aq,_,sent⟩
  obtain ⟨watch,armed,span⟩ := cmd.doorbell req admin events clear bell kept aq sent
  have quiet : Span e sig EgressRun.QuietTx k x l d := by
    apply path.map
    intro _ _ _ _ _ chk
    unfold EgressRun.QuietTx Tx.txDoorbellWrites
    rw [chk.1.live.quiet.2.2]
    rfl
  refine ⟨⟨out,watch,armed,?_,quiet.trans span⟩,cmd.queueBell edges req admin aq sent hb quiet⟩
  · have frame := (out.saved cmd.call.slot 0x123fed8).frame
    have eq : NanoTime.mhz y.cpu.external = NanoTime.mhz x.cpu.external := by
      unfold NanoTime.mhz
      apply Frame.load frame
      have hw := cmd.call.ready.cpu.world
      refine ⟨by decide,by decide,fun p lo hi => ?_⟩
      have input := NanoTime.mhz_input.2.2 p lo hi
      have protected' : NicAdmin.Protected w p :=
        ⟨Inputs.stable hw input,regionOutside hw p (.inl (.inr (.inr input)))⟩
      change NicAdmin.Protected w p ∧ ¬ Window 0x123fe28 96 p ∧
        (¬ Window 0x123ff60 2 p ∧ p ≠ 0x123ff63) ∧
        ¬ Window 0x123fed8 64 p ∧ ¬ Window 0x62a9e0 2 p
      simp only [BitVec.reduceToNat] at lo hi
      have skip : p ≠ 0x123ff63 := by
        intro hit
        have address : p.toNat = 0x123ff63 := congrArg BitVec.toNat hit
        omega
      refine ⟨protected',?_,⟨?_,skip⟩,?_,?_⟩
      all_goals try unfold Window
      all_goals omega
    rw [eq]; exact cmd.nz

theorem Launched.respondTx (pre : Launched w e sig b start h up k x l z)
    (cmd : Entered w e sig b start h up i a k x) (hb : Booted pin w e b)
    (edges : QueueEdges w e sig b) (same : TxSame z.nic.dev x.nic.dev)
    (initial : BootCq e sig b l z)
    (lead : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k x l z)
    (checks : Span e sig (RunIngress.BootCheck e sig) k x l z) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) l z
      (fun j y => Returned w e sig b start h up k x j y ∧ BootCq e sig b j y ∧
        TxSame y.nic.dev x.nic.dev ∧ Span e sig (RunIngress.BootCheck e sig) k x j y) := by
  have poll := pre.launch.poll hb.2.1 cmd.call.slot cmd.si (by decide) cmd.cx
    pre.nz pre.armed.polling (by decide)
  have proof := BootPair.planPairedWith (w := w)
    (H := Span e sig (PC.protect (PollEdge w e sig)) l z)
    poll (.zero _ _) (fun edge chk prior =>
      ⟨(Assembly.Tick.nicRead (b := b) chk.1.pre.read).replay,prior.snoc edge chk⟩)
  apply (proof.map (Q := PC.protect (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ chk => ⟨.nicRead chk.1.1.pre.read,chk.1.2⟩)).weaken
  rintro j y ⟨out,path⟩
  have full := lead.trans (path.map fun _ _ _ _ _ chk => ⟨chk.1.pre.read,chk.2⟩)
  have quiet := pre.quiet.trans (path.map (by
    intro _ _ _ _ _ chk
    unfold EgressRun.QuietTx Tx.txDoorbellWrites
    rw [chk.1.pre.live.quiet.2.2]; rfl))
  obtain ⟨hist,zero⟩ := LinkPoll.checkedHistory hb cmd.history.tx cmd.history.mac cmd.zero full quiet
  have polls := pre.watch.rx.bootAlong hb initial.tx path fun dma chk => by
    obtain ⟨m,ret,cpu⟩ := chk.1.cpu
    have empty := chk.1.pre.live.quiet.2.2
    refine ⟨.ofFrame empty ret (cpu.mono ?_) (cpu.mono ?_) (fun _ => cpu.mono ?_),?_⟩
    · intro p hp
      exact .inl (by rw [dma]; exact RunService.region_dma hp)
    · exact fun _ hp => .inr (hp.bar _)
    · intro p hp
      exact .inl (by rw [dma]; exact RunService.aq_dma hp)
    · unfold EgressRun.QuietTx Tx.txDoorbellWrites
      rw [empty]
      rfl
  have watch := pre.watch.through path
  have armed := pre.armed.through (path.map fun _ _ _ _ _ chk => chk.1)
  refine ⟨⟨out,watch,armed,full,hist,zero,
    ⟨watch.rx,cmd.rx.words.frame (replyFrame out).2⟩,?_⟩,initial.adminPoll hb path,
    (pre.watch.queuePoll edges path).trans same,checks.trans polls⟩
  intro ok
  have le := full.fold (fun n _ => k ≤ n) (Nat.le_refl _) (fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev)
  obtain ⟨paid,_,queues,off⟩ := watch.success cmd.paid cmd.rx out le ok
  exact ⟨paid,queues,off⟩

theorem Entered.runTx (cmd : Entered w e sig b start h up i a k x)
    (edges : QueueEdges w e sig b) (carry : AdminCq w e sig b) (initial : BootCq e sig b k x)
    (hb : Booted pin w e b) (req : Request x.nic.dev) (admin : AdminRegs x.nic.cfg x.cpu.external)
    (events : AenqRegs x.nic.cfg x.cpu.external) (clear : ClearFrom 10 x.cpu.external) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) k x
      (fun j y => Returned w e sig b start h up k x j y ∧ BootCq e sig b j y ∧
        TxSame y.nic.dev x.nic.dev ∧ Span e sig (RunIngress.BootCheck e sig) k x j y) := by
  have ready : ReadyToSubmit 10 x :=
    ⟨cmd.paid.state.dma,cmd.paid.state.idle.admin,fun impossible => (Nat.lt_irrefl _ impossible).elim,
      ⟨cmd.paid.state.dma,cmd.paid.state.idle,cmd.paid.state.aenq,.inr cmd.paid.state.programmed⟩⟩
  apply (LinkPoll.ticks b (cmd.launchTx edges hb req admin events clear).plan).bind
  rintro l z ⟨⟨launch,same,checks⟩,path⟩
  exact launch.respondTx cmd hb edges same (carry cmd.call ready launch.launch initial) path checks

end Kernel.Proofs.Direct.NicBar.LinkDisable
