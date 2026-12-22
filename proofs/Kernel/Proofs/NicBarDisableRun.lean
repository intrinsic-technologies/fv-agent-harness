import Kernel.Proofs.NicBarDisablePaid
import Kernel.Proofs.NicBarDisableLaunch
import Kernel.Proofs.NicAdminSubmitRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open NicAdmin.Submit (CallReturned Armed ClearFrom PollEdge)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Returned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start h : Nat) (up : Bool) (k : Nat) (x : PlatformState)
    (j : Nat) (y : PlatformState) : Prop where
  out : CallReturned w e 0x123fe88 0x123ff60 0x123fed8 0x209322 10 x y
  watch : Watch e sig b start h up j y
  armed : Armed 10 y
  path : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k x j y
  history : RxHistory w e sig b k x j y
  zero : FlagZero (traceWith e sig b) j
  rx : RunService.BootRx e sig b j y
  accepted : y.cpu.GPR[0].setWidth 32 ≠ 0 → Ack.Settled e sig b start h up j y ∧
    LinkDrain.Queues y ∧ ∃ d, DisabledAt (traceWith e sig b) (obsWith e sig b) d j

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y a z : PlatformState} {start i j l k h : Nat} {up : Bool}

theorem Launched.respond (pre : Launched w e sig b start h up k x l z)
    (cmd : Entered w e sig b start h up i a k x) (hb : Booted pin w e b)
    (lead : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k x l z) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) l z
      (Returned w e sig b start h up k x) := by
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
  refine ⟨out,watch,armed,full,hist,zero,
    ⟨watch.rx,cmd.rx.words.frame (replyFrame out).2⟩,?_⟩
  intro ok
  have le := full.fold (fun n _ => k ≤ n) (Nat.le_refl _) (fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev)
  obtain ⟨paid,_,queues,off⟩ := watch.success cmd.paid cmd.rx out le ok
  exact ⟨paid,queues,off⟩

theorem Entered.run (cmd : Entered w e sig b start h up i a k x)
    (hb : Booted pin w e b) (req : Request x.nic.dev) (admin : AdminRegs x.nic.cfg x.cpu.external)
    (events : AenqRegs x.nic.cfg x.cpu.external) (clear : ClearFrom 10 x.cpu.external) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) k x
      (Returned w e sig b start h up k x) := by
  have start := cmd.launch hb.2.1 req admin events clear
  apply (LinkPoll.ticks b start.plan).bind
  rintro l z ⟨launch,path⟩
  exact launch.respond cmd hb path

end Kernel.Proofs.Direct.NicBar.LinkDisable
