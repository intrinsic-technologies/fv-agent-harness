import Kernel.Proofs.NicBarDisableWatch
import Kernel.Proofs.NicBarDisableCapture
import Kernel.Proofs.NicBarAqSignal
import Kernel.Proofs.NicBarLinkDisable

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open NicAdmin.Submit (Signalled Sent AtBell Armed ClearFrom ReadyToSubmit)
open FlowCert (disableBytes)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y c d a : PlatformState} {start i j l k h : Nat} {up : Bool}

theorem Entered.doorbell (cmd : Entered w e sig b start h up i a k x)
    (req : Request x.nic.dev) (admin : AdminRegs x.nic.cfg x.cpu.external)
    (events : AenqRegs x.nic.cfg x.cpu.external) (clear : ClearFrom 10 x.cpu.external)
    (_bell : AtBell w e 0x123fe88 0x123ff60 0x209322 10 disableBytes x c d)
    (kept : NicAdmin.Submit.Preserved 10 x d) (aq : AqRun h up e sig k x l d)
    (sent : Sent w e sig 10 disableBytes l d j y) :
    Watch e sig b start h up j y ∧ Armed 10 y ∧ Span e sig EgressRun.QuietTx l d j y := by
  have posted := (cmd.rx.active.through aq.rx).1
  have pending := req.keep aq.same
  have ar := aq.admin admin
  have fired : ∀ {n z out o}, NicAdmin.Submit.Fired w e sig 10 disableBytes l d n z out o →
      let capture := DmaRun.captureStep z.nic.cfg z.nic.dev (NicAdmin.Submit.sentRam z 10)
      DmaRun.PollReady z.nic.cfg capture.nic capture.ram ∧ Watch e sig b start h up (n+1) out := by
    intro n z out o f
    have pauses := f.pauses.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ g => g.1
    obtain ⟨ctl,credits⟩ := aq.state.throughQuiet pauses
    have here : RunService.Active e sig b 0 [] n z := by
      obtain ⟨live,run⟩ := posted
      obtain ⟨⟨tail,next⟩,_⟩ := run.follow pauses
      exact ⟨live ++ tail,next⟩
    have before := pending.keep ctl.same
    have path := aq.trace.trans ctl.trace
    have cv := (path.traced cmd.paid.actual cmd.paid.covered).1
    have hist := cmd.paid.history.extend path cmd.paid.actual cmd.paid.covered
    refine ⟨before.captureReady here ctl.state.idle.admin f.issued.edge f.retired f.event f.wireBytes,?_⟩
    exact before.startWatch here {ctl.state with aenq := ctl.aenq (aq.aenq events)}
      f.issued.edge f.retired f.event f.wireBytes cv hist (credits.trans (aq.credits.trans cmd.paid.paid))
  have armed := sent.armed (by decide) pending.head pending.clean
    kept.ready.free ar (clear.frame kept.acq)
    (.live (.idle kept.ready.free posted.programmed posted.rxReady.toProgrammed posted.rxReady.cqId))
    (fun f => (fired f).1)
  obtain ⟨n,z,o,rfl,f⟩ := sent.last
  have pauses := f.pauses.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ g => g.1
  have after := (fired f).2
  refine ⟨after,armed,(pauses.map (Q := EgressRun.QuietTx)
    (fun _ _ _ _ _ pause => pause.noTx)).snoc f.issued.edge ?_⟩
  unfold EgressRun.QuietTx Tx.txDoorbellWrites
  rw [f.event]
  rfl

structure Launched (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start h : Nat) (up : Bool) (k : Nat) (x : PlatformState)
    (j : Nat) (y : PlatformState) : Prop where
  launch : Signalled w e sig 0x123fe88 0x123ff60 0x209322 10 disableBytes k x j y
  watch : Watch e sig b start h up j y
  armed : Armed 10 y
  nz : NanoTime.mhz y.cpu.external ≠ 0
  quiet : Span e sig EgressRun.QuietTx k x j y

theorem Entered.launch (cmd : Entered w e sig b start h up i a k x)
    (he : EnvValid c6iMetalLayout e)
    (req : Request x.nic.dev) (admin : AdminRegs x.nic.cfg x.cpu.external)
    (events : AenqRegs x.nic.cfg x.cpu.external) (clear : ClearFrom 10 x.cpu.external) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 116 k x
      (Launched w e sig b start h up k x) := by
  have state := cmd.paid.state
  have ready : ReadyToSubmit 10 x :=
    ⟨state.dma,state.idle.admin,(fun impossible => (Nat.lt_irrefl _ impossible).elim),
      state.dma,state.idle,state.aenq,.inr state.programmed⟩
  apply (cmd.call.signalEvents (i := k) (sig := sig) he ready cmd.paid.state).weaken
  rintro j y ⟨out,l,c,d,path,bell,kept,aq,_,sent⟩
  obtain ⟨watch,armed,span⟩ := cmd.doorbell req admin events clear bell kept aq sent
  refine ⟨out,watch,armed,?_,(path.map ?_).trans span⟩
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

end Kernel.Proofs.Direct.NicBar.LinkDisable
