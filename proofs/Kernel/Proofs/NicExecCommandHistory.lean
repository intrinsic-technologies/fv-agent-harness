import Kernel.Proofs.NicExecCommandFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicAdmin.Submit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j k l h t start : Nat} {regs r : Regs}
  {sp ptr dst ret p : Addr} {m n : Ram}

structure Trail (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start i : Nat) (x : PlatformState) : Prop where
  pre : RunGuardCold.AdminPrefix w e sig b i x
  tables : UserRun.TableFrame b x
  flag : NicBar.FlagZero (traceWith e sig b) i
  events : NicBar.EventHistory (traceWith e sig b) (obsWith e sig b) start i

theorem Trail.advance (pre : Trail w e sig b start i x) (hb : Booted pin w e b)
    (tx : EgressRun.BeforeTx e sig b i x) (mac : EgressRun.Adopted w e sig b i)
    (path : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x j y)
    (idle : Span e sig EgressRun.QuietTx i x j y)
    (events : Span e sig (fun _ => NicBar.EventTrace) i x j y)
    (fixed : Frame (nicFixed w) x.cpu.external y.cpu.external) :
    Trail w e sig b start j y ∧ NicBar.RxHistory w e sig b i x j y := by
  obtain ⟨hist,flag⟩ := NicBar.LinkPoll.checkedHistory hb tx mac pre.flag path idle
  exact ⟨⟨pre.pre.read hb path,pre.tables.trans (fixed.mono fun _ => Gdt.fixed hb.1),
    flag,pre.events.extend events tx.state tx.cover⟩,hist⟩

structure Cursor (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (regs : Regs) (start h i : Nat) (x : PlatformState) : Prop where
  caller : Queue.AtCaller w e sig b t regs h i x
  trail : Trail w e sig b start i x
  marks : ClearFrom h x.cpu.external
  pre : Between h x.nic.dev
  credit : 5 ≤ h → x.nic.dev.ctrl.credits = 16

theorem Start.cursor (p : Start w e sig b t regs r i x)
    (pre : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x) :
    Cursor w e sig b t regs i 2 i x :=
  ⟨p.caller,⟨pre,tables,p.flag,.ofSpan (.zero _ _) p.caller.tx.state p.caller.tx.cover p.produced⟩,
    p.marks,p.between,by intro; omega⟩

theorem Cursor.guard (p : Cursor w e sig b t regs start h i x) (hb : Booted pin w e b)
    (path : Span e sig (PC.protect (Guarded w e sig)) i x j y)
    (fixed : Frame (nicFixed w) x.cpu.external y.cpu.external)
    (next : Queue.AtCaller w e sig b t regs h j y) (clear : ClearFrom h y.cpu.external)
    (control : NicBar.ControlRun 0 false e sig i x j y)
    (credits : y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits) :
    Cursor w e sig b t regs start h j y := by
  have checks := path.map (Q := PC.protect (NicAdmin.ReadCheck w e sig)) fun _ _ _ _ _ step =>
    ⟨.inl step.1,step.2⟩
  have hist := p.trail.advance hb p.caller.tx p.caller.mac checks
    (path.map fun _ _ _ _ _ step => step.1.1.noTx) control.trace fixed
  have quiet := p.pre.through p.caller.events.dma path fun u => u.1.1.tracked.quiet.2.2
  exact ⟨next,hist.1,clear,quiet,fun le => credits.trans (p.credit le)⟩

theorem Cursor.feature (p : Cursor w e sig b t regs start h i x) (hb : Booted pin w e b)
    (span : Features.SpanAt w e sig r i x j y) : Cursor w e sig b t regs start h j y := by
  obtain ⟨next,clear,_,control,credits⟩ := span.advance hb p.caller p.marks
  refine p.guard hb span.path (span.frame.mono ?_) next clear control credits
  rintro a ⟨stable,_,stack,words⟩
  refine ⟨stable,?_⟩
  unfold Window at stack words ⊢
  omega

theorem Cursor.queue (p : Cursor w e sig b t regs start h i x) (hb : Booted pin w e b)
    (span : Queue.CallerSpan w e sig i x j y) (ready : NicBar.Ready w e y) :
    Cursor w e sig b t regs start h j y := by
  obtain ⟨next,_,control,credits⟩ := span.advance hb p.caller ready
  exact p.guard hb span.path span.fixed next (p.marks.frame (Queue.acqFrame control)) control credits

theorem Cursor.paid (p : Cursor w e sig b t regs start 4 i x) (hb : Booted pin w e b)
    (out : Features.Paid w e sig r i x j y) :
    Cursor w e sig b t regs start 4 j y ∧ y.nic.dev.ctrl.credits = 16 := by
  obtain ⟨next,clear,_,_⟩ := out.advance hb p.caller p.marks
  obtain ⟨l,a,o,rfl,pauses,ret,event⟩ := out.credit.observed
  have idle : Span e sig EgressRun.QuietTx i x (l+1) y := by
    refine (pauses.map (Q := EgressRun.QuietTx) fun _ _ _ _ _ irq =>
      irq.quiet.noTx).snoc ret.edge ?_
    unfold EgressRun.QuietTx Tx.txDoorbellWrites
    rw [event]
    rfl
  have checks := out.path.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    fun _ _ _ _ _ u => ⟨.inr (.inr (.inr u.1)),u.2⟩
  have fixed : Frame (nicFixed w) x.cpu.external y.cpu.external :=
    out.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩
  have hist := p.trail.advance hb p.caller.tx p.caller.mac checks idle out.control.trace fixed
  exact ⟨⟨next,hist.1,clear,p.pre.pay p.caller.events out.credit,by intro; omega⟩,out.credits⟩

end Kernel.Proofs.Direct.NicExec.Admin
