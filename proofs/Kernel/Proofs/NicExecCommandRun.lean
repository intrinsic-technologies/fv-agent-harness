import Kernel.Proofs.NicExecCommandBell
import Kernel.Proofs.NicBarAqSignal
import Kernel.Proofs.BootContinuationPlan
import Kernel.Proofs.ColdGuardPagingNicProbe

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open NicAdmin FlowCert NicBar
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m n : Ram} {s a t : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}
  {e : PlatformEnv} {sig : SignalSchedule} {x y : PlatformState} {o : StepObs} {h k : Nat}

open Kernel.Spec.Statement Registry Submit
variable {w : InitialWorld} {b : PlatformState} {i j : Nat} {sp ptr dst ret : Addr}

structure Ready (h : Nat) (x : PlatformState) : Prop where
  lo : 2 ≤ h
  hi : h < 10
  pre : Between h x.nic.dev
  credit : h = 4 → x.nic.dev.ctrl.credits = 16
  zero : h = 9 → RssZero x.cpu.external
  marks : ClearFrom h x.cpu.external
  state : EventState 0 false x
  admin : AdminRegs x.nic.cfg x.cpu.external
  aenq : AenqRegs x.nic.cfg x.cpu.external

structure Issued (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (sp ptr ret : Addr) (h i : Nat) (b : PlatformState) (k : Nat) (x : PlatformState) : Prop where
  signal : Signalled w e sig sp ptr ret h (request h) i b k x
  armed : Armed h x
  watch : Watching h x
  credits : x.nic.dev.ctrl.credits = b.nic.dev.ctrl.credits
  events : Span e sig (fun _ => EventTrace) i b k x
  path : Span e sig (PC.protect (ReadCheck w e sig)) i b k x

theorem Ready.signal (p : Ready h b) (he : EnvValid c6iMetalLayout e)
    (call : Call w e sp ptr ret h (request h) b) :
    Resume.PlanCost e sig (PC.protect (ReadCheck w e sig)) 116 i b
      (Issued w e sig sp ptr ret h i b) := by
  apply (call.signalEvents (sig := sig) (i := i) he (p.pre.submit p.state.dma p.admin p.aenq)
    p.state).history.weaken
  rintro j y ⟨path,_,original,l,c,d,prior,bell,keep,run,_,signal⟩
  have pre := p.pre.through p.state.dma prior fun q => q.1.live.quiet.2.2
  obtain ⟨watch,arm,paid,events⟩ := sent signal pre run.state p.lo p.hi
    (fun eq => run.credits.trans (p.credit eq)) (run.admin p.admin) (run.aenq p.aenq)
    (fun eq => AdminData.zero bell.data (p.zero eq)) (p.marks.frame keep.acq)
  exact ⟨original,arm,watch,paid.trans run.credits,run.trace.trans events,path⟩

theorem frequency (call : Call w e sp ptr ret h (request h) b) (buf : ReplyBuffer sp dst)
    (fr : Frame (ReturnKept w sp ptr dst) b.cpu.external x.cpu.external) :
    NanoTime.mhz x.cpu.external = NanoTime.mhz b.cpu.external := by
  apply fr.load
  have lo := call.slot.clock.1
  have high := call.top
  have low := call.sep
  have reply := buf.1
  have slots := call.slot.regions
  have addr : (ptr+3).toNat = ptr.toNat+3 := addr_sum ptr 3 (by omega)
  refine ⟨by decide,by decide,fun p start stop => ?_⟩
  have hp := NanoTime.mhz_input.2.2 p start stop
  have hw := call.ready.cpu.world
  refine ⟨⟨Inputs.stable hw hp,regionOutside hw p (.inl (.inr (.inr hp)))⟩,?_,⟨?_,?_⟩,?_,?_⟩
  all_goals
    simp only [BitVec.reduceToNat] at start stop
    first
    | unfold Window; omega
    | intro eq; have := congrArg BitVec.toNat eq; omega

structure Returned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (sp ptr dst ret : Addr) (h i : Nat) (b : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  call : CallReturned w e sp ptr dst ret h b y
  cut : ∃ k x, Issued w e sig sp ptr ret h i b k x ∧
    Span e sig (PC.protect (PollEdge w e sig)) k x j y
  watch : Watching h y
  marks : ClearFrom (h+1) y.cpu.external
  credits : y.nic.dev.ctrl.credits = b.nic.dev.ctrl.credits
  events : Span e sig (fun _ => EventTrace) i b j y
  path : Span e sig (PC.protect (ReadCheck w e sig)) i b j y

theorem Issued.finish (q : Issued w e sig sp ptr ret h i b k x)
    (path : Span e sig (PC.protect (PollEdge w e sig)) k x j y)
    (call : CallReturned w e sp ptr dst ret h b y) : Returned w e sig sp ptr dst ret h i b j y := by
  have checks := path.map (Q := PollEdge w e sig) fun _ _ _ _ _ u => u.1
  obtain ⟨watch,credits,events⟩ := q.watch.through checks
  exact ⟨call,⟨k,x,q,path⟩,watch,(q.armed.through checks).later,credits.trans q.credits,
    q.events.trans events,q.path.trans (path.map fun _ _ _ _ _ u => ⟨u.1.pre.read,u.2⟩)⟩

theorem Returned.success (q : Returned w e sig sp ptr dst ret h i b j y)
    (ax : y.cpu.GPR[0].setWidth 32 ≠ 0) :
    EventState 0 false y ∧ Between (h+1) y.nic.dev ∧ payload h y.cpu.external := by
  obtain ⟨idle,layout,reply⟩ := q.watch.returned q.call ax
  obtain ⟨head,ok,free⟩ := q.call.clean (by have := q.watch.hi; omega) ax
  exact ⟨idle,⟨q.watch.state.inactive,free,head,ok,layout⟩,reply⟩

theorem Ready.run (p : Ready h b) (he : EnvValid c6iMetalLayout e)
    (call : Call w e sp ptr ret h (request h) b) (si : b.cpu.GPR[6] = dst)
    (buf : ReplyBuffer sp dst) (count : b.cpu.GPR[1] = 0x17d78400)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) (low : ret.toNat < 2^30) :
    Resume.Plan e sig (PC.protect (ReadCheck w e sig)) i b
      (Returned w e sig sp ptr dst ret h i b) := by
  refine (p.signal (sig := sig) (i := i) he call).plan.bind ?_
  intro k x q
  have speed := frequency call buf (q.signal.saved call.slot dst).frame
  have poll := q.signal.poll he call.slot si buf count (by rw [speed]; exact nz) q.armed.polling low
  have logged := BootPair.planPairedWith (w := w)
    (H := Span e sig (PC.protect (PollEdge w e sig)) k x) poll (.zero _ _)
    (fun edge step path => ⟨step.1.pre.read.modelReplay,path.snoc edge step⟩)
  apply (logged.map (Q := PC.protect (ReadCheck w e sig))
    (fun _ _ _ _ _ u => ⟨u.1.1.pre.read,u.1.2⟩)).weaken
  exact fun done => q.finish done.2 done.1

end Kernel.Proofs.Direct.NicExec.Admin
