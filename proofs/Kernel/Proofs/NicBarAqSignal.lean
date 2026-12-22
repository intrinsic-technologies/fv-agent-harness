import Kernel.Proofs.NicBarAqStores
import Kernel.Proofs.NicAdminSubmitArmed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert
open EntryRestore.Handoff (StringStep)
open NicBar (AqPath AqQuiet)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d z : PlatformState} {s a ret : Addr} {h i n head : Nat} {cmd : ByteArray} {up : Bool}
  {Q : View → Prop}

private theorem writeSpan (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (pre : ReadyToSubmit h b) (proof : AqPath n (view b))
    (prog : PC.GuardPath n (view b) (LoaderBoundary.KeepsDirection (view b) Q)) :
    Resume.PlanCost e sig (AqPath.CheckStep w e sig) n i b
      (fun j c => Span e sig (PC.protect (Guarded w e sig)) i b j c ∧
        StringStep b c ∧ Live.Ready w e c ∧ ReadyToSubmit h c ∧ DmaBacked c.cpu.external ∧
        ∃ y, Q y ∧ Matches y (view c) ∧ Frame (completionPhase w h).kept y.ram c.cpu.external) := by
  apply (AqPath.follow (i := i) (sig := sig) (completionPhase w h) he ready.toReady
    pre ready.dmaBacked proof prog).history.weaken
  rintro _ _ ⟨path,_,live,after,mem,_,post,mt,fr⟩
  have es := path.fold (fun _ a => a.cpu.ES = b.cpu.ES) rfl
    (fun _ _ _ _ prev edge step => (StringStep.flowES edge step.1.1.1).trans prev)
  exact ⟨path.map (fun _ _ _ _ _ p => p.1),StringStep.ofResult es post mt,live,after,mem,_,post.1,mt,fr⟩

theorem Opened.headerEvents (pre : Opened w e s a ret h cmd z b)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (buf : Inside Workspace a 64)
    (top : a.toNat+64 ≤ 0x1240000) (ready : ReadyToSubmit h b) :
    Resume.PlanCost e sig (AqPath.CheckStep w e sig) 6 i b
      (fun _ c => StringStep b c ∧ BodyStart w e a h cmd b c ∧ Preserved h b c) := by
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.putHeader (x := view b)
    pre.pc hh pre.offset pre.tag pre.ptr buf top pre.opcode
  have check := AqPath.header (x := view b) pre.pc hh pre.offset pre.ptr buf
  apply (writeSpan (i := i) (sig := sig) he pre.ready ready check cert.direction).weaken
  rintro k c ⟨path,str,live,post,back,x,out,mt,fr⟩
  refine ⟨str,pre.afterHeader buf path live back out mt (fr.mono fun _ hp => .inl hp) post.quiet,
    post,?_⟩
  rw [out.ram] at fr
  exact (Completion.header _ _ _).trans (fr.mono fun _ hp => .inr hp)

theorem BodyStart.bodyEvents (pre : BodyStart w e a h cmd b c)
    (he : EnvValid c6iMetalLayout e) (buf : Inside Workspace a 64) (ready : ReadyToSubmit h c) :
    Resume.PlanCost e sig (AqPath.CheckStep w e sig) 75 i c
      (fun _ d => AdminCopied w e a h c d ∧ Preserved h c d) := by
  have cert := PC.Checked.FlowCert.adminCopyPath (x := view c) pre.pc pre.slot pre.index pre.ptr buf
  have check := AqPath.body (x := view c) pre.pc pre.slot pre.index pre.ptr buf
  apply (AqPath.follow (i := i) (sig := sig) (completionPhase w h) he pre.ready.toReady
    ready pre.ready.dmaBacked check cert).weaken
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

theorem BodyStart.copyEvents (pre : BodyStart w e a h cmd b c) (he : EnvValid c6iMetalLayout e)
    (buf : Inside Workspace a 64) (ready : ReadyToSubmit h c) :
    Resume.PlanCost e sig (AqPath.CheckStep w e sig) 75 i c
      (fun _ d => StringStep c d ∧ BodyEnd w e a h cmd b d ∧ Preserved h c d) := by
  apply (pre.bodyEvents (i := i) (sig := sig) he buf ready).history.weaken
  rintro j d ⟨path,_,out,fr⟩
  have steps := path.map (Q := Guarded w e sig) fun _ _ _ _ _ g => g.1.1
  have keep : KeepsRegs [0,1,2] b.cpu.GPR d.cpu.GPR :=
    (pre.keep.mono (by simp)).trans (out.regs.mono (by simp))
  refine ⟨StringStep.copied steps out,⟨out.barReady pre.ready steps,out.pc,
    (out.regs 6 (by decide) (by decide)).trans pre.base,
    (out.regs 7 (by decide) (by decide)).trans pre.ptr,
    (out.regs 13 (by decide) (by decide)).trans pre.tag,keep,pre.stable.trans out.stable,
    ?_,c,pre,out⟩,fr⟩
  exact (out.stable.load (n := 8) ((buf.sub 3 1 (by decide)).mono
    fun _ hp => Inputs.stable pre.ready.cpu.world (.inl hp))).trans pre.flag

theorem BodyEnd.ownerEvents (pre : BodyEnd w e a h cmd b d)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (buf : Inside Workspace a 64)
    (ready : ReadyToSubmit h d) :
    Resume.PlanCost e sig (AqPath.CheckStep w e sig) 4 i d
      (fun _ z => StringStep d z ∧ Posted w e h cmd b z ∧ Preserved h d z) := by
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.putOwner (x := view d)
    pre.pc hh pre.base pre.tag pre.ptr buf pre.flag
  have check := AqPath.owner (x := view d) pre.pc hh pre.base pre.tag pre.ptr buf
  apply (writeSpan (i := i) (sig := sig) he pre.ready ready check cert.direction).weaken
  rintro k z ⟨path,str,live,post,back,x,out,mt,fr⟩
  refine ⟨str,pre.afterOwner hh path live back out mt (fr.mono fun _ hp => .inl hp),post,?_⟩
  rw [out.ram] at fr
  exact (Completion.aqWrite _ h 3 (cmd[3]! ||| 1).toBitVec (by decide)).trans
    (fr.mono fun _ hp => .inr hp)

theorem Opened.postEvents (pre : Opened w e s a ret h cmd z b)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (buf : Inside Workspace a 64)
    (top : a.toNat+64 ≤ 0x1240000) (ready : ReadyToSubmit h b) :
    Resume.PlanCost e sig (AqPath.CheckStep w e sig) 85 i b
      (fun _ c => StringStep b c ∧ Posted w e h cmd b c ∧ Preserved h b c) := by
  refine (pre.headerEvents he hh buf top ready).bind (m := 79) ?_
  rintro k c ⟨left,start,first⟩
  refine (start.copyEvents he buf first.ready).bind (m := 4) ?_
  rintro l d ⟨middle,body,second⟩
  exact (body.ownerEvents he hh buf second.ready).weaken fun out =>
    ⟨left.trans (middle.trans out.1),out.2.1,first.trans (second.trans out.2.2)⟩

theorem Call.prepareEvents (q : Call w e s a ret h cmd b) (he : EnvValid c6iMetalLayout e)
    (ready : ReadyToSubmit h b) (state : NicBar.EventState head up b) :
    Resume.PlanCost e sig (PC.protect (PreAq w e sig)) 115 i b (fun j d =>
      (∃ c, AtBell w e s a ret h cmd b c d) ∧ Preserved h b d ∧ NicBar.AqRun head up e sig i b j d) := by
  have start := openPlan (sig := sig) (i := i) he q.ready q.slot q.pc q.sp q.di q.top
    q.sep q.tail q.bound q.back q.bytes
  refine (start.history.map (Q := PC.protect (PreAq w e sig))
    (fun _ _ _ _ _ u => ⟨.inl u.1,u.2⟩)).bind (m := 90) ?_
  rintro k x ⟨path,_,pre⟩
  obtain ⟨next,fr⟩ := ready.through path
  have body := pre.postEvents (i := k) (sig := sig) he q.bound q.buffer q.top next
  refine (body.history.map (Q := PC.protect (PreAq w e sig))
    (fun _ _ _ _ _ u => ⟨.inr (.inl u.1.1),u.1.2⟩)).bind (m := 5) ?_
  rintro l c ⟨stores,_,str,out,mid⟩
  have stage := pre.stage q.slot ready.quiet path str out
  have tail := stage.toBell (sig := sig) (i := l) he q.slot q.sep q.top q.bound q.tail mid.ready.quiet
  apply (tail.history.map (Q := PC.protect (PreAq w e sig))
    (fun _ _ _ _ _ u => ⟨.inl u.1,u.2⟩)).weaken
  rintro j d ⟨final,_,bell⟩
  obtain ⟨free,rest⟩ := mid.ready.through final
  have entry := path.map (Q := AqQuiet e sig) fun _ _ _ _ _ step => .ofQuiet step.1.1
  have cpu := entry.trans ((stores.map fun _ _ _ _ _ step => step.2).trans
    (final.map fun _ _ _ _ _ step => .ofQuiet step.1.1))
  exact ⟨⟨c,bell⟩,⟨free,fr.trans (mid.mem.trans rest)⟩,state.aq cpu⟩

theorem Call.signalEvents (q : Call w e s a ret h cmd b) (he : EnvValid c6iMetalLayout e)
    (ready : ReadyToSubmit h b) (state : NicBar.EventState head up b) :
    Resume.PlanCost e sig (PC.protect (ReadCheck w e sig)) 116 i b (fun j y =>
      Signalled w e sig s a ret h cmd i b j y ∧
      ∃ l c d, Span e sig (PC.protect (PreAq w e sig)) i b l d ∧
        AtBell w e s a ret h cmd b c d ∧ Preserved h b d ∧ NicBar.AqRun head up e sig i b l d ∧
        Span e sig (PC.protect (NicBar.Checked w e sig)) l d j y ∧ Sent w e sig h cmd l d j y) := by
  have before := q.prepareEvents (sig := sig) (i := i) he ready state
  refine (before.history.map (Q := PC.protect (ReadCheck w e sig))
    (fun _ _ _ _ _ u => ⟨u.1.read,u.2⟩)).bind (m := 1) ?_
  rintro l d ⟨path,_,⟨c,bell⟩,kept,run⟩
  have ring := bell.ring (sig := sig) (i := l) he q.bound kept.ready.quiet kept.ready.empty
  apply (ring.history.map (Q := PC.protect (ReadCheck w e sig))
    (fun _ _ _ _ _ u => ⟨.inr (.inr (.inr u.1)),u.2⟩)).weaken
  rintro j y ⟨finish,_,sent⟩
  exact ⟨⟨l,c,d,path,bell,kept,finish,sent⟩,l,c,d,path,bell,kept,run,finish,sent⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
