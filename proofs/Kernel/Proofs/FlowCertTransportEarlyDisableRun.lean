import Kernel.Proofs.FlowCertTransportEarlyDisableEntry
import Kernel.Proofs.NicBarDisableRun
import Kernel.Proofs.FlowCertTransportEarlyCommand

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar NicBar.LinkDisable
open NicAdmin.Submit (ClearFrom ReadyToSubmit)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {start : Nat} {up : Bool}

theorem disableLaunchKept (cmd : LinkDisable.Entered w e sig b start h up i a k x)
    (he : EnvValid c6iMetalLayout e)
    (req : LinkDisable.Request x.nic.dev) (admin : AdminRegs x.nic.cfg x.cpu.external)
    (events : AenqRegs x.nic.cfg x.cpu.external) (clear : ClearFrom 10 x.cpu.external) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 116 k x
      (Launched w e sig b start h up k x) := by
  have ready : ReadyToSubmit 10 x :=
    ⟨cmd.paid.state.dma,cmd.paid.state.idle.admin,fun impossible => (Nat.lt_irrefl _ impossible).elim,
      ⟨cmd.paid.state.dma,cmd.paid.state.idle,events,.inr cmd.paid.state.programmed⟩⟩
  apply (aqSignal cmd.call (i := k) (sig := sig) he ready cmd.paid.state).weaken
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

theorem disableRespondKept (pre : Launched w e sig b start h up k x l z)
    (cmd : LinkDisable.Entered w e sig b start h up i a k x) (hb : Booted pin w e b)
    (lead : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k x l z) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) l z
      (LinkDisable.Returned w e sig b start h up k x) := by
  have poll := pollKept pre.launch hb.2.1 cmd.call.slot cmd.si (by decide) cmd.cx
    pre.nz pre.armed.polling (by decide)
  apply ((pollHistoryKept poll).map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ chk => chk.relabel (.nicRead chk.logged.1))).weaken
  rintro j y ⟨out,path⟩
  have full := lead.trans (path.map fun _ _ _ _ _ chk => ⟨chk.1.pre.read,chk.2⟩)
  have quiet := pre.quiet.trans (path.map (by
    intro _ _ _ _ _ chk
    unfold EgressRun.QuietTx Tx.txDoorbellWrites
    rw [chk.1.pre.live.quiet.2.2]; rfl))
  obtain ⟨hist,zero⟩ := LinkPoll.checkedHistory hb cmd.history.tx cmd.history.mac cmd.zero full quiet
  have watch := pre.watch.through path
  have armed := pre.armed.through (path.map fun _ _ _ _ _ chk => chk.1)
  refine ⟨out,watch,armed,full,hist,zero,
    ⟨watch.rx,cmd.rx.words.frame (replyFrame out).2⟩,?_⟩
  intro ok
  have le := full.fold (fun n _ => k ≤ n) (Nat.le_refl _) (fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev)
  obtain ⟨paid,_,queues,off⟩ := watch.success cmd.paid cmd.rx out le ok
  exact ⟨paid,queues,off⟩

theorem disableRunKept (cmd : LinkDisable.Entered w e sig b start h up i a k x)
    (hb : Booted pin w e b) (req : LinkDisable.Request x.nic.dev) (admin : AdminRegs x.nic.cfg x.cpu.external)
    (events : AenqRegs x.nic.cfg x.cpu.external) (clear : ClearFrom 10 x.cpu.external) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) k x
      (LinkDisable.Returned w e sig b start h up k x) := by
  have start := disableLaunchKept cmd hb.2.1 req admin events clear
  apply (linkTicksKept b start.plan).bind
  rintro l z ⟨launch,path⟩
  exact disableRespondKept launch cmd hb path

end Kernel.Proofs.Direct.NetRun.Early
