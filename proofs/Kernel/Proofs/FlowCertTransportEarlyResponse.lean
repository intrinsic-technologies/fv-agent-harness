import Kernel.Proofs.FlowCertTransportEarlyBar
import Kernel.Proofs.PortCodecBootPC

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.prologue

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k i j n : Nat} {o : StepObs} {P Q : Check} {R : Resume.Post}

theorem Kept.relabel (h : Kept P i a c o) (q : Q i a c o) : Kept Q i a c o :=
  ⟨⟨q,h.logged.2⟩,h.other,h.budget⟩

theorem Kept.before (path : Span e sig (Kept P) i a j c)
    (prior : PC.Before (traceWith e sig b) i) (atI : traceWith e sig b i = a)
    (cov : CoveredPrefix e sig b i) : PC.Before (traceWith e sig b) j :=
  prior.through atI cov (P := P) (path.map fun _ _ _ _ _ q => q.logged)

variable [Kernel.Proofs.NetworkConfig]

theorem guarded {S : View → Prop} (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (cert : Guard n (view b) (LoaderBoundary.KeepsDirection (view b) S)) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) n i b
      (fun _ c => StringStep b c ∧ Live.Ready w e c ∧ ∃ y, S y ∧ Matches y (view c) ∧
        Frame (Resume.StableByte w) y.ram c.cpu.external) := by
  apply (followGuard (i := i) (sig := sig) he h cert).history.weaken
  rintro j c ⟨path,_,live,_,post,mt,fr⟩
  have es := path.fold (fun _ a => a.cpu.ES = b.cpu.ES) rfl
    (fun _ _ _ _ prev _ step => (quietES step.logged.1.1).trans prev)
  exact ⟨StringStep.ofResult es post mt,live,_,post.1,mt,fr⟩

theorem barPlan (path : Resume.PlanCost e sig (NicBar.Checked w e sig) n i b R)
    (hw : valid w) (free : b.cpu.Event_Blocked.NMI_BLOCKED = false)
    (no : PC.skip b) (other : b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) :
    Resume.PlanCost e sig (Kept (NicBar.Checked w e sig)) n i b
      (fun j c => StringStep b c ∧ R j c) := by
  apply (Bar.protectCost path.history hw free no other).weaken
  rintro _ _ ⟨span,_,post⟩
  exact ⟨StringStep.through span (fun _ _ _ _ h => StringStep.bar h),post⟩

theorem beforeBarStrings (cur : RunMac.Cursor w e sig b i a) (he : EnvValid c6iMetalLayout e)
    (h : NicExec.Start w e a) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 13 i a (fun j c =>
      StringStep a c ∧ RunMac.Cursor w e sig b j c ∧ NicExec.BeforeBar w e a c) := by
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.prologue (x := view a) h.pc h.sp h.fresh
  apply (guarded (sig := sig) (i := i) he h.live cert.direction).history.weaken
  rintro j c ⟨path,_,step,live,y,⟨pc,setup,fr⟩,mt,stable⟩
  have cpu := path.map (Q := NicExec.Guarded w e sig) fun _ _ _ _ _ g => g.logged.1
  have quiet := cpu.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ g => g.1
  obtain ⟨cold,_⟩ := NicExec.coldThrough quiet h.cold
  have frame : Frame (fun p => Resume.StableByte w p ∧ NicExec.OffSetup p)
      a.cpu.external c.cpu.external :=
    (fr.mono fun _ hp => hp.2).trans (stable.mono fun _ hp => hp.1)
  have tables : Frame BootPT.area a.cpu.external c.cpu.external := by
    apply frame.mono
    intro p hp
    refine ⟨Inputs.stable h.live.cpu.world (Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold NicExec.OffSetup Window
    omega
  exact ⟨step,cur.prologue h.live.cpu.world h.cold cpu,
    ⟨live,(NicExec.cr3Through quiet).trans h.root,h.boot.frame tables,h.slots.frame tables,
      .cold cold,NicExec.dmaThrough quiet h.cold.dma h.backed⟩,cold,mt.pc.trans pc,
    setup.transfer mt.regs mt.mem,frame⟩

theorem response (h : Ramfs.Returned w e sig b k i a) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (Kept (BootPair.Paired w e sig (NicExec.InitCheck w e sig))) 15 i a
      (fun j c => StringStep a c ∧ RunGuardCold.Response w e sig b i a j c ∧
        Ramfs.Ready w c.cpu.external) := by
  have prior : k ≤ i := Nat.le_trans (Nat.le_add_right _ _) h.lower
  have pre := BootPair.BeforeRoles.ramfs hb h.paging.1 h.afterAt.base h.ret h.out.rows
  obtain ⟨l,lo,hi,session⟩ :=
    ColdGuard.Session.ofCold hb h.afterAt.base h.ret.paging prior h.out.clock
  have call := beforeBarStrings (h.afterAt.mac hb) hb.2.1 (h.start hb)
  refine (call.history.map (Q := Kept (BootPair.Paired w e sig (NicExec.InitCheck w e sig)))
    fun _ _ _ _ _ q => q.relabel ⟨.inl q.logged.1,q.logged.1.modelReplay⟩).bind (m := 2) ?_
  rintro r d ⟨path,_,step,cur,before⟩
  have send := cur.responsePlan hb.2.1 before.ready (.cold before.cold) before.pc before.setup.base
  have writes := barPlan send hb.1 before.ready.cpu.free
    (fun eq => NicBar.ip208cbe.notExec (before.pc.symm.trans eq))
    (fun eq => Bar.firstNotRx NicBar.ip208cbe (before.pc.symm.trans eq))
  apply (writes.history.map (Q := Kept (BootPair.Paired w e sig (NicExec.InitCheck w e sig)))
    fun _ _ _ _ _ q => q.relabel ⟨.inr q.logged.1,q.logged.1.modelReplay⟩).weaken
  rintro j c ⟨device,_,preserved,after,prog,addr⟩
  have out := before.programmed prog addr
  have cpu := path.map (Q := NicExec.Guarded w e sig) fun _ _ _ _ _ g => g.logged.1
  have bars := device.map (Q := NicBar.Checked w e sig) fun _ _ _ _ _ g => g.logged.1
  obtain ⟨cov,atR,_⟩ := cpu.traced h.afterAt.reached.actual h.afterAt.reached.covered
  refine ⟨step.trans preserved,?_,h.ready.response hb.1 out⟩
  exact ⟨after,.ofParts h.afterAt.base h.ret.pc cpu bars,
    ⟨out,pre.frame hb.1 out.frame,r,d,cpu,before,bars⟩,
    l,lo,hi,session.response out,r,d,cpu,before,bars,
    (session.beforeBar before).barTrace hb.1 bars atR cov⟩

theorem bootResponse (hb : Booted pin w e b) (sig : SignalSchedule) :
    Resume.PlanCost e sig (Kept (PortCodec.KernelEarly w e sig)) (Ramfs.total w + 15) 0 b
      (PortCodec.ResponseHistory w e sig b) := by
  have start := (ramfs hb sig).history
  apply (start.map (Q := Kept (PortCodec.KernelEarly w e sig))
    (fun _ _ _ _ _ h => h.relabel (PortCodec.coldEarly h.logged.1))).bind (m := 15)
  rintro l a ⟨path,_,⟨j,ret⟩,strings⟩
  have prior := Kept.before (b := b) path .zero rfl covered_zero
  apply ((response ret hb).history.map (Q := Kept (PortCodec.KernelEarly w e sig))
    (fun _ _ _ _ _ h => h.relabel (PortCodec.initEarly h.logged.1))).weaken
  rintro _ _ ⟨last,_,step,out,ready⟩
  have before := Kept.before last prior ret.afterAt.reached.actual ret.afterAt.reached.covered
  exact ⟨j,l,a,ret,out,ready,before,step.ready strings,step⟩

end Kernel.Proofs.Direct.NetRun.Early
