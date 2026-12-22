import Kernel.Proofs.NicExecQueueCaller
import Kernel.Proofs.NicExecRssReturn
import Kernel.Proofs.NicAdminSubmitPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b x y : PlatformState} {i j h : Nat} {r : Regs} {ret prior : Addr} {cmd : ByteArray}

structure Command (w : InitialWorld) (e : PlatformEnv) (h : Nat) (cmd : ByteArray)
    (ret base : Addr) (y : PlatformState) : Prop where
  call : NicAdmin.Submit.Call w e 0x123fde8 0x123ff60 0x209f53 h cmd y
  entry : ∃ a, FlowCert.SubmitStart w e cmd ret a y ∧
    a.cpu.GPR[5] = 0x123ffd0 ∧ a.cpu.GPR[14] = base

theorem CallerSpan.command (span : CallerSpan w e sig i x j y) (hw : valid w)
    (tail : memLoad x.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 h) (bound : h < 13)
    (start : FlowCert.SubmitStart w e cmd ret a y) (bp : a.cpu.GPR[5] = 0x123ffd0) :
    Command w e h cmd ret a.cpu.GPR[14] y := by
  refine ⟨⟨start.ready,.inr (.inl rfl),start.pc,start.sp,start.rdi,by decide,by decide,
    (span.tail hw).trans tail,bound,start.word.read,?_⟩,a,start,bp,rfl⟩
  intro k hk
  have reg : (view y).reg 7 = 0x123ff60 := start.rdi
  rw [← reg]
  exact start.command k hk

theorem Reentered.command (next : Reentered w e r prior cmd ret x y)
    (span : CallerSpan w e sig i x j y) (hw : valid w)
    (tail : memLoad x.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 h) (bound : h < 13) :
    Command w e h cmd ret r[14] y := by
  obtain ⟨a,start,bp,base⟩ := next.savedBase
  rw [← base]
  exact span.command hw tail bound start bp

theorem Command.resume {base : Addr} (q : Command w e h cmd ret base x)
    (ready : NicBar.Ready w e y) (pc : y.cpu.RIP = 0x209f53)
    (sp : y.cpu.GPR[4] = 0x123fdf0)
    (regs : KeepsRegs [0,1,2,4,6,7,8] x.cpu.GPR y.cpu.GPR)
    (reads : Frame FlowCert.SubmitRead x.cpu.external y.cpu.external)
    (kept : Frame (Window 0x123fe70 32) x.cpu.external y.cpu.external) :
    ∃ r, FlowCert.SubmitResume w e cmd r ret y ∧ r[5] = 0x123ffd0 ∧ r[14] = base := by
  obtain ⟨a,start,bp,bx⟩ := q.entry
  exact ⟨a.cpu.GPR,start.resume ready pc sp regs reads kept,bp,bx⟩

theorem RssCall.path (out : RssCall w e sig b r i x j y) :
    Span e sig (PC.protect (AdminCheck w e sig)) i x j y := by
  obtain ⟨k,z,left,_,right,_⟩ := out.entry
  exact (left.map (Q := PC.protect (AdminCheck w e sig))
    fun _ _ _ _ _ q => ⟨.inr (.inr q.1),q.2⟩).trans
    (right.map fun _ _ _ _ _ q => ⟨.inl q.1,q.2⟩)

theorem RssCall.controls (out : RssCall w e sig b r i x j y) (hw : valid w) :
    Frame BootPair.ResetWords.area x.cpu.external y.cpu.external := by
  apply out.frame.mono
  intro p hp
  refine ⟨Inputs.stable hw (.inl (BootPair.ResetWords.workspace hp)),?_⟩
  unfold BootPair.ResetWords.area Window at hp
  unfold FlowCert.queueOutside Window
  omega

theorem RssCall.fixed (out : RssCall w e sig b r i x j y) :
    Frame (nicFixed w) x.cpu.external y.cpu.external := by
  apply out.frame.mono
  intro p hp
  refine ⟨hp.1,?_⟩
  have off := hp.2.2.1
  unfold Window at off
  unfold FlowCert.queueOutside Window
  omega

theorem RssCall.command (out : RssCall w e sig b r i x j y) (hw : valid w)
    (tail : memLoad x.cpu.external 0x62a9e0 16 = 9) :
    NicAdmin.Submit.Call w e 0x123fde8 0x123fe30 0x20a044 9 FlowCert.queueBytes y := by
  obtain ⟨_,_,_,_,_,rss⟩ := out.entry
  obtain ⟨_,_,entry,_⟩ := rss.entry
  have control : Inside BootPair.ResetWords.area 0x62a9d8 10 :=
    ⟨by decide,by decide,fun _ lo hi => .inr (.inl ⟨lo,hi⟩)⟩
  have count := (out.controls hw).load (a := 0x62a9e0) (n := 16) (control.sub 8 2 (by decide))
  refine ⟨rss.ready,.inr (.inl rfl),entry.pc,entry.sp,entry.rdi,by decide,by decide,
    count.trans tail,by decide,entry.ret.read,?_⟩
  intro k hk
  have reg : (view y).reg 7 = 0x123fe30 := entry.rdi
  rw [← reg]
  exact rss.command k hk

theorem RssCall.report (out : RssCall w e sig b r i x j y)
    {k : Nat} (prev : BootPair.BeforeReport w e sig b k i x) :
    BootPair.BeforeReport w e sig b k j y := by
  obtain ⟨_,_,_,_,_,rss⟩ := out.entry
  exact prev.through (out.path.map fun _ _ _ _ edge q => q.1.beforeConsole edge)
    rss.ready.toReady out.fixed

end Kernel.Proofs.Direct.NicExec.Queue
