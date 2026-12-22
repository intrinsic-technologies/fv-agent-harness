import Kernel.Proofs.FlowCertTransportEarlyEvents
import Kernel.Proofs.NicAdminSubmitPrepare
import Kernel.Proofs.NicAdminSubmitArmed
import Kernel.Proofs.NicBarAqStores

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicAdmin NicAdmin.Submit FlowCert
open NicBar (AqPath AqQuiet)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

nic_direction FlowCert.adminCopyPath

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.start
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.prepareBell
kept_path NicAdmin.Submit.putHeader
kept_path NicAdmin.Submit.putOwner
kept_path FlowCert.adminCopyPath

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d z model : PlatformState} {s a ret : Addr} {h i head : Nat} {up : Bool} {cmd : ByteArray}

theorem aqOpen (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (hs : Slot s) (pc : b.cpu.RIP = 0x209d70) (sp : b.cpu.GPR[4] = s)
    (di : b.cpu.GPR[7] = a) (top : a.toNat+64 ≤ 0x1240000) (sep : s.toNat+8 ≤ a.toNat)
    (tail : memLoad b.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 h) (hh : h < 13)
    (back : memLoad b.cpu.external s 64 = ret)
    (bytes : ∀ j, j < 64 → peek b.cpu.external (a + BitVec.ofNat 64 j) = some cmd[j]!) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 25 i b
      (fun _ => Opened w e s a ret h cmd b) := by
  have low : 0x1220000 ≤ s.toNat := by rcases hs with rfl | rfl | rfl <;> decide
  have buf : Inside Workspace a 64 :=
    ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.start (x := view b)
    hs pc sp di buf (by omega) tail hh
  apply (pcHistory (guarded (i := i) (sig := sig) he ready.toReady cert.direction)).weaken
  rintro j c ⟨path,_,str,live,y,out,mt,fr⟩
  have hw := live.cpu.world
  have kept : Frame (NicAdmin.Submit.Kept w s a) b.cpu.external c.cpu.external :=
    ((out.frame hs buf).mono fun _ hp => hp.2).trans (fr.mono fun _ hp => hp.1)
  have regs : c.cpu.GPR = y.regs := mt.regs
  have final := ready_quiet ready live (path.map fun _ _ _ _ _ q => q.1.1)
    (kept.mono fun _ => NicAdmin.Submit.Kept.table hw hs top)
  refine ⟨final,str,?_,kept,?_,?_,?_,mt.pc.trans out.pc,?_,?_,?_,?_,y,out,mt⟩
  · apply (out.saved hs buf sep back).frame hs
    apply mt.mem.mono
    intro p hp
    have room : 0x1220000 ≤ (s-48).toNat ∧ (s-48).toNat+56 ≤ 0x1240000 := by
      rcases hs with rfl | rfl | rfl <;> decide
    unfold Window at hp
    exact .inl (.inr (.inl ⟨by omega,by omega⟩))
  · apply FlowCert.submitByte
    exact (kept _ (NicAdmin.Submit.Kept.command hw hs buf sep (n := 2) (by decide) (by decide)
      (by decide))).trans (bytes 2 (by decide))
  · have addr : Inside Inputs (a+3) (8/8) :=
      (buf.sub 3 1 (by decide)).mono fun _ hp => .inl hp
    exact (mt.mem.load (n := 8) addr).trans (out.flag hs buf sep (cmd := cmd) (bytes 3 (by decide)))
  · intro n lo hi
    exact (kept _ (NicAdmin.Submit.Kept.command hw hs buf sep (by omega) hi (by omega))).trans (bytes n hi)
  · rw [regs,out.offset]
  · rw [regs,out.base]
  · rw [regs,out.cmd]
  · rw [regs,out.tag]

theorem aqBell (pre : Staged w e s a ret h cmd b c) (he : EnvValid c6iMetalLayout e)
    (quiet : AdminQuiet c) (hs : Slot s) (sep : s.toNat+8 ≤ a.toNat) (top : a.toNat+64 ≤ 0x1240000)
    (hh : h < 13) (old : memLoad b.cpu.external 0x62a9e0 16 = BitVec.ofNat 16 h) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 5 i c
      (fun _ d => AtBell w e s a ret h cmd b c d) := by
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.prepareBell (x := view c)
    pre.pc hh (pre.tail hs sep top old)
  apply (pcHistory (guarded (i := i) (sig := sig) he pre.ready.toReady cert.direction)).weaken
  rintro j d ⟨path,_,str,live,y,out,mt,fr⟩
  have plain := path.map (Q := NicExec.Guarded w e sig) fun _ _ _ _ _ u => u.1
  have inputs := AdminInput.guarded plain quiet
  have regs : d.cpu.GPR = y.regs := mt.regs
  rw [out.ram] at fr
  have stable : Frame (TailKept w) c.cpu.external d.cpu.external := by
    refine Frame.trans (Frame.afterWrite c.cpu.external 0x62a9e0 (BitVec.ofNat 16 (h+1)) (.refl _) (by decide) ?_)
      (fr.mono fun _ hp => hp.1)
    exact fun _ hp lo hi => hp.2 ⟨lo,hi⟩
  have next := ready_quiet pre.ready live (plain.map fun _ _ _ _ _ q => q.1)
    (stable.mono fun _ => TailKept.tables live.cpu.world)
  refine ⟨pre,next,mt.pc.trans out.pc,by rw [regs,out.value],by rw [regs,out.db],?_,
    by rw [regs]; exact out.keep,pre.strings.trans str,stable,
    pre.wireBytes.frame (by omega) (inputs.mono fun _ hp => .inl hp),
    pre.data.trans (inputs.mono fun _ hp => hp.input)⟩
  have rd : Inside Inputs 0x62a9e0 2 := by direct_guard []
  exact (fr.load (n := 16) (rd.mono fun _ hp => Inputs.stable live.cpu.world hp)).trans
    (read_back _ _ _ (by decide) (by decide))

theorem aqHeader (pre : Opened w e s a ret h cmd z b)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (buf : Inside Workspace a 64)
    (top : a.toNat+64 ≤ 0x1240000) (ready : ReadyToSubmit h b) :
    Resume.PlanCost e sig (Kept (AqPath.CheckStep w e sig)) 6 i b
      (fun _ c => StringStep b c ∧ BodyStart w e a h cmd b c ∧ NicAdmin.Submit.Preserved h b c) := by
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.putHeader (x := view b)
    pre.pc hh pre.offset pre.tag pre.ptr buf top pre.opcode
  have check := AqPath.header (x := view b) pre.pc hh pre.offset pre.ptr buf
  apply (aqWriteSpan (i := i) (sig := sig) he pre.ready ready check cert.direction).weaken
  rintro k c ⟨path,str,live,post,back,x,out,mt,fr⟩
  refine ⟨str,pre.afterHeader buf path live back out mt (fr.mono fun _ hp => .inl hp) post.quiet,
    post,?_⟩
  rw [out.ram] at fr
  exact (Completion.header _ _ _).trans (fr.mono fun _ hp => .inr hp)

theorem aqBody (pre : BodyStart w e a h cmd b c)
    (he : EnvValid c6iMetalLayout e) (buf : Inside Workspace a 64) (ready : ReadyToSubmit h c) :
    Resume.PlanCost e sig (Kept (AqPath.CheckStep w e sig)) 75 i c
      (fun _ d => AdminCopied w e a h c d ∧ NicAdmin.Submit.Preserved h c d) := by
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.adminCopyPath (x := view c) pre.pc pre.slot pre.index pre.ptr buf
  have check := AqPath.body (x := view c) pre.pc pre.slot pre.index pre.ptr buf
  apply (aqFollow (i := i) (sig := sig) (completionPhase w h) he pre.ready.toReady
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

theorem aqCopy (pre : BodyStart w e a h cmd b c) (he : EnvValid c6iMetalLayout e)
    (buf : Inside Workspace a 64) (ready : ReadyToSubmit h c) :
    Resume.PlanCost e sig (Kept (AqPath.CheckStep w e sig)) 75 i c
      (fun _ d => StringStep c d ∧ BodyEnd w e a h cmd b d ∧ NicAdmin.Submit.Preserved h c d) := by
  apply (aqBody (i := i) (sig := sig) pre he buf ready).history.weaken
  rintro j d ⟨path,_,out,fr⟩
  have steps := path.map (Q := Guarded w e sig) fun _ _ _ _ _ g => g.logged.1.1.1
  have keep : KeepsRegs [0,1,2] b.cpu.GPR d.cpu.GPR :=
    (pre.keep.mono (by simp)).trans (out.regs.mono (by simp))
  refine ⟨StringStep.copied steps out,⟨out.barReady pre.ready steps,out.pc,
    (out.regs 6 (by decide) (by decide)).trans pre.base,
    (out.regs 7 (by decide) (by decide)).trans pre.ptr,
    (out.regs 13 (by decide) (by decide)).trans pre.tag,keep,pre.stable.trans out.stable,
    ?_,c,pre,out⟩,fr⟩
  exact (out.stable.load (n := 8) ((buf.sub 3 1 (by decide)).mono
    fun _ hp => Inputs.stable pre.ready.cpu.world (.inl hp))).trans pre.flag

theorem aqOwner (pre : BodyEnd w e a h cmd b d)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (buf : Inside Workspace a 64)
    (ready : ReadyToSubmit h d) :
    Resume.PlanCost e sig (Kept (AqPath.CheckStep w e sig)) 4 i d
      (fun _ z => StringStep d z ∧ Posted w e h cmd b z ∧ NicAdmin.Submit.Preserved h d z) := by
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Submit.putOwner (x := view d)
    pre.pc hh pre.base pre.tag pre.ptr buf pre.flag
  have check := AqPath.owner (x := view d) pre.pc hh pre.base pre.tag pre.ptr buf
  apply (aqWriteSpan (i := i) (sig := sig) he pre.ready ready check cert.direction).weaken
  rintro k z ⟨path,str,live,post,back,x,out,mt,fr⟩
  refine ⟨str,pre.afterOwner hh path live back out mt (fr.mono fun _ hp => .inl hp),post,?_⟩
  rw [out.ram] at fr
  exact (Completion.aqWrite _ h 3 (cmd[3]! ||| 1).toBitVec (by decide)).trans
    (fr.mono fun _ hp => .inr hp)

theorem aqPost (pre : Opened w e s a ret h cmd z b)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (buf : Inside Workspace a 64)
    (top : a.toNat+64 ≤ 0x1240000) (ready : ReadyToSubmit h b) :
    Resume.PlanCost e sig (Kept (AqPath.CheckStep w e sig)) 85 i b
      (fun _ c => StringStep b c ∧ Posted w e h cmd b c ∧ NicAdmin.Submit.Preserved h b c) := by
  refine (aqHeader pre he hh buf top ready).bind (m := 79) ?_
  rintro k c ⟨left,start,first⟩
  refine (aqCopy start he buf first.ready).bind (m := 4) ?_
  rintro l d ⟨middle,body,second⟩
  exact (aqOwner body he hh buf second.ready).weaken fun out =>
    ⟨left.trans (middle.trans out.1),out.2.1,first.trans (second.trans out.2.2)⟩

theorem aqPrepare (q : Call w e s a ret h cmd b) (he : EnvValid c6iMetalLayout e)
    (ready : ReadyToSubmit h b) (state : NicBar.EventState head up b) :
    Resume.PlanCost e sig (Kept (PreAq w e sig)) 115 i b (fun j d =>
      (∃ c, AtBell w e s a ret h cmd b c d) ∧ NicAdmin.Submit.Preserved h b d ∧ NicBar.AqRun head up e sig i b j d) := by
  have start := aqOpen (sig := sig) (i := i) he q.ready q.slot q.pc q.sp q.di q.top
    q.sep q.tail q.bound q.back q.bytes
  refine ((pcHistory start).map (Q := Kept (PreAq w e sig))
    (fun _ _ _ _ _ u => u.relabel (.inl u.logged.1))).bind (m := 90) ?_
  rintro k x ⟨path,_,pre⟩
  obtain ⟨next,fr⟩ := ready.through path
  have body := aqPost (i := k) (sig := sig) pre he q.bound q.buffer q.top next
  refine (body.history.map (Q := Kept (PreAq w e sig))
    (fun _ _ _ _ _ u => u.relabel (.inr (.inl u.logged.1.1.1)))).bind (m := 5) ?_
  rintro l c ⟨stores,_,str,out,mid⟩
  have stage := pre.stage q.slot ready.quiet path str out
  have tail := aqBell (sig := sig) (i := l) stage he mid.ready.quiet q.slot q.sep q.top q.bound q.tail
  apply ((pcHistory tail).map (Q := Kept (PreAq w e sig))
    (fun _ _ _ _ _ u => u.relabel (.inl u.logged.1))).weaken
  rintro j d ⟨final,_,bell⟩
  obtain ⟨free,rest⟩ := mid.ready.through final
  have entry := path.map (Q := AqQuiet e sig) fun _ _ _ _ _ step => .ofQuiet step.1.1
  have cpu := entry.trans ((stores.map fun _ _ _ _ _ step => step.logged.1.2).trans
    (final.map fun _ _ _ _ _ step => .ofQuiet step.1.1))
  exact ⟨⟨c,bell⟩,⟨free,fr.trans (mid.mem.trans rest)⟩,state.aq cpu⟩

theorem aqSignal (q : Call w e s a ret h cmd b) (he : EnvValid c6iMetalLayout e)
    (ready : ReadyToSubmit h b) (state : NicBar.EventState head up b) :
    Resume.PlanCost e sig (Kept (ReadCheck w e sig)) 116 i b (fun j y =>
      Signalled w e sig s a ret h cmd i b j y ∧
      ∃ l c d, Span e sig (PC.protect (PreAq w e sig)) i b l d ∧
        AtBell w e s a ret h cmd b c d ∧ NicAdmin.Submit.Preserved h b d ∧ NicBar.AqRun head up e sig i b l d ∧
        Span e sig (PC.protect (NicBar.Checked w e sig)) l d j y ∧ Sent w e sig h cmd l d j y) := by
  have before := aqPrepare (sig := sig) (i := i) q he ready state
  refine ((pcHistory before).map (Q := Kept (ReadCheck w e sig))
    (fun _ _ _ _ _ u => u.relabel u.logged.1.read)).bind (m := 1) ?_
  rintro l d ⟨path,_,⟨c,bell⟩,kept,run⟩
  have ring := bell.ring (sig := sig) (i := l) he q.bound kept.ready.quiet kept.ready.empty
  have fired := (Bar.followStores bell.ready.cpu.world ring
    (Bar.unblocked bell.ready.cpu.free (by rw [bell.pc]; decide))).weaken fun out => out.1
  apply ((pcHistory fired).map (Q := Kept (ReadCheck w e sig))
    (fun _ _ _ _ _ u => u.relabel (.inr (.inr (.inr u.logged.1))))).weaken
  rintro j y ⟨finish,_,sent⟩
  exact ⟨⟨l,c,d,path,bell,kept,finish,sent⟩,l,c,d,path,bell,kept,run,finish,sent⟩

end Kernel.Proofs.Direct.NetRun.Early
