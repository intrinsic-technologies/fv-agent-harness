import Kernel.Proofs.QueueBootAdminPagesPhase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d z model : PlatformState} {s a ret : Addr} {h i : Nat} {cmd : ByteArray}

open EgressRun

theorem Opened.headerKeptCq (pre : Opened w e s a ret h cmd z b)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (buf : Inside Workspace a 64)
    (top : a.toNat+64 ≤ 0x1240000) (ready : AdminPages.Start h b) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 6 i b
      (fun _ c => StringStep b c ∧ BodyStart w e a h cmd b c ∧ AdminPages.Held h b c) := by
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.putHeader (x := view b)
    pre.pc hh pre.offset pre.tag pre.ptr buf top pre.opcode
  apply (StringStep.flow (i := i) (sig := sig) (AdminPages.phase w h) he pre.ready.toReady
    ready pre.ready.dmaBacked cert.direction).history.weaken
  rintro k c ⟨path,_,str,live,post,back,x,out,mt,fr⟩
  have next : AdminPages.Start h c := post
  refine ⟨str,pre.afterHeader buf path live back out mt (fr.mono fun _ hp => .inl hp)
    next.ready.quiet,next,?_⟩
  rw [out.ram] at fr
  exact (AdminPages.Page.header _ _ _).trans (fr.mono fun _ hp => .inr hp)

theorem BodyStart.bodyKeptCq (pre : BodyStart w e a h cmd b c)
    (he : EnvValid c6iMetalLayout e) (buf : Inside Workspace a 64) (ready : AdminPages.Start h c) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 75 i c
      (fun _ d => AdminCopied w e a h c d ∧ AdminPages.Held h c d) := by
  have cert := PC.Checked.FlowCert.adminCopyPath (x := view c) pre.pc pre.slot pre.index pre.ptr buf
  apply (followProtected (i := i) (sig := sig) (AdminPages.phase w h) he pre.ready.toReady
    ready pre.ready.dmaBacked cert).weaken
  rintro _ d ⟨live,post,back,y,done,mt,fr⟩
  have regs : d.cpu.GPR = y.regs := mt.regs
  obtain ⟨f,hf⟩ := done.flags
  refine ⟨⟨live,back,mt.pc.trans done.pc,by rw [regs]; exact done.index,
    by rw [regs]; exact done.regs,⟨f,mt.flags.trans hf⟩,?_,?_,?_⟩,post,?_⟩
  · exact fun j lo hi => (fr _ (.inl (.inr (adminInput h hi)))).trans
      (done.byte buf pre.ready.cpu.present lo hi)
  · exact (done.mem.stable (adminInside h)).trans (fr.mono fun _ hp => .inl (.inl hp))
  · exact fun p hp => (fr p (.inl (.inr hp.1))).trans (done.mem.frame p hp.2)
  · exact fun p hp => (fr p (.inr hp)).trans (done.mem.frame p hp.offBody)

theorem BodyStart.copyKeptCq (pre : BodyStart w e a h cmd b c) (he : EnvValid c6iMetalLayout e)
    (buf : Inside Workspace a 64) (ready : AdminPages.Start h c) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 75 i c
      (fun _ d => StringStep c d ∧ BodyEnd w e a h cmd b d ∧ AdminPages.Held h c d) := by
  apply (pre.bodyKeptCq (i := i) (sig := sig) he buf ready).history.weaken
  rintro j d ⟨path,_,out,fr⟩
  have steps := path.map (Q := Guarded w e sig) fun _ _ _ _ _ g => g.1
  have keep : KeepsRegs [0,1,2] b.cpu.GPR d.cpu.GPR :=
    (pre.keep.mono (by simp)).trans (out.regs.mono (by simp))
  refine ⟨StringStep.copied steps out,⟨out.barReady pre.ready steps,out.pc,
    (out.regs 6 (by decide) (by decide)).trans pre.base,
    (out.regs 7 (by decide) (by decide)).trans pre.ptr,
    (out.regs 13 (by decide) (by decide)).trans pre.tag,keep,pre.stable.trans out.stable,
    ?_,c,pre,out⟩,fr⟩
  exact (out.stable.load (n := 8) ((buf.sub 3 1 (by decide)).mono
    fun _ hp => Inputs.stable pre.ready.cpu.world (.inl hp))).trans pre.flag

theorem BodyEnd.ownerKeptCq (pre : BodyEnd w e a h cmd b d)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (buf : Inside Workspace a 64)
    (ready : AdminPages.Start h d) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 4 i d
      (fun _ z => StringStep d z ∧ Posted w e h cmd b z ∧ AdminPages.Held h d z) := by
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.putOwner (x := view d)
    pre.pc hh pre.base pre.tag pre.ptr buf pre.flag
  apply (StringStep.flow (i := i) (sig := sig) (AdminPages.phase w h) he pre.ready.toReady
    ready pre.ready.dmaBacked cert.direction).history.weaken
  rintro k z ⟨path,_,str,live,post,back,x,out,mt,fr⟩
  refine ⟨str,pre.afterOwner hh path live back out mt (fr.mono fun _ hp => .inl hp),post,?_⟩
  rw [out.ram] at fr
  exact (AdminPages.Page.aqWrite _ h 3 (cmd[3]! ||| 1).toBitVec (by decide)).trans
    (fr.mono fun _ hp => .inr hp)

theorem Opened.postKeptCq (pre : Opened w e s a ret h cmd z b)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (buf : Inside Workspace a 64)
    (top : a.toNat+64 ≤ 0x1240000) (ready : AdminPages.Start h b) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 85 i b
      (fun _ c => StringStep b c ∧ Posted w e h cmd b c ∧ AdminPages.Held h b c) := by
  refine (pre.headerKeptCq he hh buf top ready).bind (m := 79) ?_
  rintro k c ⟨left,start,first⟩
  refine (start.copyKeptCq he buf first.ready).bind (m := 4) ?_
  rintro l d ⟨middle,body,second⟩
  exact (body.ownerKeptCq he hh buf second.ready).weaken fun out =>
    ⟨left.trans (middle.trans out.1),out.2.1,first.trans (second.trans out.2.2)⟩

theorem Call.stageKeptCq (q : Call w e s a ret h cmd b) (he : EnvValid c6iMetalLayout e)
    (ready : AdminPages.Start h b) :
    Resume.PlanCost e sig (PC.protect (PreAq w e sig)) 110 i b
      (fun _ c => Staged w e s a ret h cmd b c ∧ AdminPages.Held h b c) := by
  have start := openPlan (sig := sig) (i := i) he q.ready q.slot q.pc q.sp q.di q.top
    q.sep q.tail q.bound q.back q.bytes
  refine (start.history.map (Q := PC.protect (PreAq w e sig))
    (fun _ _ _ _ _ u => ⟨.inl u.1,u.2⟩)).bind (m := 85) ?_
  rintro k c ⟨path,_,pre⟩
  obtain ⟨next,fr⟩ := ready.through path
  apply ((pre.postKeptCq (i := k) (sig := sig) he q.bound q.buffer q.top next).map
    (Q := PC.protect (PreAq w e sig)) (fun _ _ _ _ _ u => ⟨.inr (.inl u.1),u.2⟩)).weaken
  exact fun out => ⟨pre.stage q.slot ready.ready.quiet path out.1 out.2.1,
    out.2.2.ready,fr.trans out.2.2.mem⟩

theorem Call.prepareKeptCq (q : Call w e s a ret h cmd b) (he : EnvValid c6iMetalLayout e)
    (ready : ReadyToSubmit h b) (tx : BeforeTx e sig model i b) :
    Resume.PlanCost e sig (PC.protect (PreAq w e sig)) 115 i b
      (fun _ d => (∃ c, AtBell w e s a ret h cmd b c d) ∧ Preserved h b d ∧
        Frame CqBytes b.cpu.external d.cpu.external) := by
  refine (q.stageKeptCq he ⟨ready,tx.idle⟩).bind (m := 5) ?_
  rintro k c ⟨pre,kept⟩
  have tail := pre.toBell (sig := sig) (i := k) he q.slot q.sep q.top q.bound q.tail
    kept.ready.ready.quiet
  apply (tail.history.map (Q := PC.protect (PreAq w e sig))
    (fun _ _ _ _ _ u => ⟨.inl u.1,u.2⟩)).weaken
  rintro j d ⟨path,_,out⟩
  have full := kept.trans (kept.ready.through path)
  exact ⟨⟨c,out⟩,⟨full.ready.ready,full.mem.mono fun _ hp => .inl hp⟩,
    full.mem.mono fun _ hp => .inr hp⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
