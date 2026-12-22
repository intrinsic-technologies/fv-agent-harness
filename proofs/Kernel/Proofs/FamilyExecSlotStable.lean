import Kernel.Proofs.AssemblyExecStable
import Kernel.Proofs.AssemblyDriverFramedPlan
import Kernel.Proofs.AssemblyExecReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a : PlatformState} {i : Fin 16} {x : View} {Q : View → Prop}

def StableCursor (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => SlotModel.Ready w e b ∧ SlotModel.KernelState b ∧
    SlotModel.Kept a b ∧ SlotModel.DataKept a b ∧
    ∃ x, Safe.Proof n x Q ∧ Matches x (view b) ∧ Frame (Resume.StableByte w) x.ram b.cpu.external

theorem stableNormal :
    Resume.Normal e sig (Step w e sig) (Resume.Eligible sig) (StableCursor w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,x,proof,mt,stable⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.1.original.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      SlotModel.ordinary (op := op) h clear (atSite.symm ▸ site.1.original) guard'
    have ret : SlotModel.Retirement w e sig k b c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ site.1.original,guard',tracked,t,issue,svc⟩
    rw [eq] at issue res
    have log := safe (reading e sig op k b)
    have miss : StoresAvoid Driver.Miss e sig k b := by
      intro q v mem bad
      rw [issue.log] at mem
      exact log.2 q v mem (.inl (.inr bad))
    have fr := issueFrame issue h.world svc History.protectedInput
      (log.mono (fun _ hp => .inl (.inl hp))).2
    have words := issueFrame issue h.world svc Words.input (log.mono (fun _ hp => .inr hp)).2
    have chk : RequestStep w e sig k b c o :=
      ⟨⟨.inr ⟨op,ret⟩,SlotModel.LoaderBoundary.beforeStore issue log.1⟩,
        fr.mono fun _ hp => .inl hp⟩
    have hist : History.Step w e sig k b c o :=
      ⟨chk,fun hit => site.1.skip (atSite.symm.trans hit),ret.mxcsrOf site.1.mxcsr,
        fr.mono (fun _ hp => .inr hp),⟨fun _ => ret.site.bytes.1,h.masked⟩⟩
    exact ⟨n,c,o,rfl,edge,
      ⟨⟨⟨hist,miss⟩,fun hit => site.2 (atSite.symm.trans hit)⟩,words,
        .inr (by rw [issue.log]; exact protectedRows log)⟩,
      ⟨post,ret.kernel seg,keep.trans ret.kept,data.trans ret.data,_,cont _,(mt.apply _).trans res,
        History.stableIssue stable issue svc⟩,carry⟩

theorem stablePauses (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (Step w e sig) (Resume.Eligible sig) (StableCursor w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,x,proof,mt,stable⟩ more go
  have ip : inText b.cpu.RIP ∧ Registry.PC.skip b ∧ b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have eq : b.cpu.RIP = pc := mt.pc.trans hpc
      unfold Registry.PC.skip
      rw [eq]
      exact ⟨site.1.original.bytes.1,site.1.skip,site.2⟩
  obtain ⟨d,c,o,r,p⟩ := SlotModel.kernelHandler he h seg.segments ip.1 go
  obtain ⟨same,res⟩ := SlotModel.Kept.resume h p.ready p.trip p.mx
  have no : Registry.PC.skip d ∧ d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    unfold Registry.PC.skip
    rw [p.trip.delivery.rip]
    decide
  have entered : RunControl d := by
    refine ⟨?_,?_⟩
    · intro _
      rw [p.trip.delivery.rip]
      exact ⟨by decide,by decide⟩
    · have eq := SlotModel.stepCpu p.trip.enter (RunNmi.uniform_enter p.prepared).1
      exact (congrArg interruptFlag eq).trans (RunNmi.enter_masked e _)
  exact ⟨_,c,p.trip.detour
    (Step.interrupt (.enter p) h.world ip.2.1 ⟨fun _ => ip.1,h.masked⟩ ip.2.2)
    (Step.interrupt (.leave p) h.world no.1 entered no.2),
    ⟨p.ready,p.kernel seg,keep.trans same,data.trans p.data,x,proof,mt.trans res,
      stable.trans p.trip.restore.frame⟩,p.consumes⟩

theorem followStable (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i a)
    (back : FlowCert.DmaBacked a.cpu.external) (proof : Safe.Proof n x Q) (mt : Matches x (view a))
    (stable : Frame (Resume.StableByte w) x.ram a.cpu.external) :
    Resume.PlanCost e sig (Step w e sig) n k a (fun _ c =>
      SlotModel.Selected w e i c ∧ HighCert.Ready w e c ∧ Kept a c ∧ DataKept a c ∧ ∃ y, Q y ∧
        Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external) := by
  have start : StableCursor w e a Q n k a := ⟨sel.ready,sel.kernel,.refl _,.refl _,x,proof,mt,stable⟩
  have plan : Resume.PlanCost e sig (Step w e sig) n k a (fun _ c =>
      Ready w e c ∧ KernelState c ∧ Kept a c ∧ DataKept a c ∧ ∃ y, Q y ∧
        Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external) := by
    refine .segment (Inv := StableCursor w e a Q) (G := Resume.Eligible sig)
      (Next := fun n m => n = m+1) (Done := fun n => n = 0) start stableNormal (stablePauses he)
      id (fun step => step) (fun done => done) ?_
    rintro _ _ _ rfl ⟨post,sc,kept,data,y,fin,my,fr⟩
    cases fin with
    | done out => exact ⟨post,sc,kept,data,y,out,my,fr⟩
  apply plan.history.weaken
  rintro _ c ⟨path,_,post,sc,kept,data,out⟩
  have history := Step.path path
  have steps := History.Step.path history
  have image := post.image sel.image (RequestStep.tables steps)
  have mem := KernelChecked.memory (RequestStep.path steps) sel.ready post kept sel.memory
  exact ⟨⟨post,sc,sel.system.transfer kept.regs,image,kept.root.trans sel.root,mem,
    by rw [data.debugctl]; exact sel.off⟩,.ofImage post image (History.Step.dmaBacked history back),kept,data,out⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed
