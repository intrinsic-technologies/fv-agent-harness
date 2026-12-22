import Kernel.Proofs.AssemblyBootPosted

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open NicAdmin.Submit (Sent ClearFrom ReadyToSubmit PollEdge)
open FlowCert (disableBytes)
open RunService (PostedRing Preserves)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d a : PlatformState} {start i j l k h : Nat} {up : Bool}

theorem Entered.sentPosted (cmd : Entered w e sig b start h up i a k x)
    (initial : PostedRing e sig b k x) (aq : AqRun h up e sig k x l d)
    (sent : Sent w e sig 10 disableBytes l d j y) (req : Request x.nic.dev) : PostedRing e sig b j y := by
  obtain ⟨n,u,o,rfl,f⟩ := sent.last
  have pauses := f.pauses.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ g => g.1
  have posted := (cmd.rx.active.through aq.rx).1
  have here : RunService.Active e sig b 0 [] n u := by
    obtain ⟨live,run⟩ := posted
    obtain ⟨⟨tail,next⟩,_⟩ := run.follow pauses
    exact ⟨live ++ tail,next⟩
  have ctl := (aq.state.throughQuiet pauses).1
  have before := req.keep (ctl.same.trans aq.same)
  have safe := here.scheduled.disable f.issued.edge f.retired before.head f.wireBytes
  exact ((initial.preserveSpan aq.rx).quietSpan pauses).next (o := o) ⟨f.issued.edge,.inl safe⟩

theorem Watch.pollPosted (pre : Watch e sig b start h up l z)
    (initial : PostedRing e sig b l z)
    (path : Span e sig (PC.protect (PollEdge w e sig)) l z j y) : PostedRing e sig b j y := by
  refine (path.fold (fun k x => Watch e sig b start h up k x ∧ PostedRing e sig b k x)
    ⟨pre,initial⟩ ?_).2
  intro k u v o acc edge chk
  have dma := acc.1.rx.scheduled.dma
  have empty := chk.1.pre.live.quiet.2.2
  obtain ⟨m,ret,cpu⟩ := chk.1.cpu
  have dmem : RunService.CpuDma e sig k u := by
    refine ⟨m,ret,cpu.mono fun _ hp => .inl ?_⟩
    rw [dma]
    exact hp
  have safe : Preserves e sig k u v o := by
    refine dmem.preserves empty ⟨?_,m,ret,cpu.mono fun _ hp => .inr (hp.bar _)⟩
    rw [empty]
    intro _ hit
    contradiction
  exact ⟨acc.1.step edge chk.1,acc.2.next (o := o) ⟨edge,.inl safe⟩⟩

theorem Entered.launchPosted (cmd : Entered w e sig b start h up i a k x)
    (initial : PostedRing e sig b k x) (he : EnvValid c6iMetalLayout e)
    (req : Request x.nic.dev) (admin : AdminRegs x.nic.cfg x.cpu.external)
    (events : AenqRegs x.nic.cfg x.cpu.external) (clear : ClearFrom 10 x.cpu.external) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 116 k x
      (fun j y => Launched w e sig b start h up k x j y ∧ PostedRing e sig b j y) := by
  have ready : ReadyToSubmit 10 x :=
    ⟨cmd.paid.state.dma,cmd.paid.state.idle.admin,fun impossible => (Nat.lt_irrefl _ impossible).elim,
      ⟨cmd.paid.state.dma,cmd.paid.state.idle,cmd.paid.state.aenq,.inr cmd.paid.state.programmed⟩⟩
  apply (cmd.call.signalEvents (i := k) (sig := sig) he ready cmd.paid.state).weaken
  rintro j y ⟨out,l,c,d,path,bell,kept,aq,_,sent⟩
  obtain ⟨watch,armed,span⟩ := cmd.doorbell req admin events clear bell kept aq sent
  refine ⟨⟨out,watch,armed,?_,(path.map ?_).trans span⟩,cmd.sentPosted initial aq sent req⟩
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
  · intro _ _ _ o _ chk
    unfold EgressRun.QuietTx Tx.txDoorbellWrites
    rw [chk.1.live.quiet.2.2]
    rfl

theorem Launched.respondPosted (pre : Launched w e sig b start h up k x l z)
    (cmd : Entered w e sig b start h up i a k x) (hb : Booted pin w e b)
    (initial : PostedRing e sig b l z)
    (lead : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k x l z) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) l z
      (fun j y => Returned w e sig b start h up k x j y ∧ PostedRing e sig b j y) := by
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
  have watch := pre.watch.through path
  have armed := pre.armed.through (path.map fun _ _ _ _ _ chk => chk.1)
  refine ⟨⟨out,watch,armed,full,hist,zero,
    ⟨watch.rx,cmd.rx.words.frame (replyFrame out).2⟩,?_⟩,pre.watch.pollPosted initial path⟩
  intro ok
  have le := full.fold (fun n _ => k ≤ n) (Nat.le_refl _) (fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev)
  obtain ⟨paid,_,queues,off⟩ := watch.success cmd.paid cmd.rx out le ok
  exact ⟨paid,queues,off⟩

theorem Entered.runPosted (cmd : Entered w e sig b start h up i a k x)
    (initial : PostedRing e sig b k x)
    (hb : Booted pin w e b) (req : Request x.nic.dev) (admin : AdminRegs x.nic.cfg x.cpu.external)
    (events : AenqRegs x.nic.cfg x.cpu.external) (clear : ClearFrom 10 x.cpu.external) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) k x
      (fun j y => Returned w e sig b start h up k x j y ∧ PostedRing e sig b j y) := by
  have start := cmd.launchPosted initial hb.2.1 req admin events clear
  apply (LinkPoll.ticks b start.plan).bind
  rintro l z ⟨⟨launch,posted⟩,path⟩
  exact launch.respondPosted cmd hb posted path

end Kernel.Proofs.Direct.NicBar.LinkDisable
