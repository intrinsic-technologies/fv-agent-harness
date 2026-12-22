import Kernel.Proofs.NetRunPidRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Pid
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i : Fin 16} {k l n j : Nat} {ip : Addr} {o : StepObs}
  {x : View} {Q : View → Prop}

structure Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  history : History.Step w e sig k a c o
  other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  bytes : Frame BudgetBytes a.cpu.external c.cpu.external

theorem Step.path (path : Span e sig (Step w e sig) k a l c) :
    Span e sig (History.Step w e sig) k a l c := path.map fun _ _ _ _ _ s => s.history

theorem Step.interrupt (h : SlotModel.KernelInterruption w e sig k a c o)
    (hw : valid w) (skip : Registry.PC.skip a) (control : RunControl a)
    (other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) : Step w e sig k a c o :=
  ⟨History.Step.interrupt h hw skip control,other,
    h.stable.mono fun _ hp => Inputs.stable hw (BudgetBytes.input hp)⟩

def Cursor (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => SlotModel.Ready w e b ∧ SlotModel.KernelState b ∧
    SlotModel.Kept a b ∧ SlotModel.DataKept a b ∧
    ∃ x, Safe.Proof n x Q ∧ Matches x (view b)

theorem normal :
    Resume.Normal e sig (Step w e sig) (Resume.Eligible sig) (Cursor w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,x,proof,mt⟩ more blocked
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
    have fr := issueFrame issue h.world svc protectedInput log.2
    have chk : RequestStep w e sig k b c o :=
      ⟨⟨.inr ⟨op,ret⟩,SlotModel.LoaderBoundary.beforeStore issue log.1⟩,
        fr.mono fun _ hp => .inl (.inl hp)⟩
    have hist : History.Step w e sig k b c o :=
      ⟨chk,fun hit => site.1.skip (atSite.symm.trans hit),ret.mxcsrOf site.1.mxcsr,
        fr.mono (fun _ hp => .inl (.inr hp)),⟨fun _ => ret.site.bytes.1,h.masked⟩⟩
    exact ⟨n,c,o,rfl,edge,
      ⟨hist,fun hit => site.2 (atSite.symm.trans hit),fr.mono fun _ hp => .inr hp⟩,
      ⟨post,ret.kernel seg,keep.trans ret.kept,data.trans ret.data,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem pauses (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (Step w e sig) (Resume.Eligible sig) (Cursor w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,x,proof,mt⟩ more go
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
    ⟨p.ready,p.kernel seg,keep.trans same,data.trans p.data,x,proof,mt.trans res⟩,p.consumes⟩

theorem follow (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i a)
    (proof : Safe.Proof n x Q) (mt : Matches x (view a)) :
    Resume.PlanCost e sig (Step w e sig) n k a (fun _ c =>
      SlotModel.Selected w e i c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
      ∃ y, Q y ∧ Matches y (view c)) := by
  have init : Cursor w e a Q n k a := ⟨sel.ready,sel.kernel,.refl _,.refl _,x,proof,mt⟩
  have run : Resume.PlanCost e sig (Step w e sig) n k a (fun _ c =>
      SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept a c ∧
      SlotModel.DataKept a c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
    refine .segment (Inv := Cursor w e a Q) (G := Resume.Eligible sig)
      (Next := fun n m => n = m+1) (Done := fun n => n = 0) init normal (pauses he)
      id (fun step => step) (fun done => done) ?_
    rintro _ _ _ rfl ⟨post,sc,kept,data,y,fin,my⟩
    cases fin with
    | done out => exact ⟨post,sc,kept,data,y,out,my⟩
  apply run.history.weaken
  rintro _ c ⟨path,_,post,sc,kept,data,out⟩
  have steps := History.Step.path (Step.path path)
  have image := post.image sel.image (RequestStep.tables steps)
  have mem := SlotModel.KernelChecked.memory (RequestStep.path steps) sel.ready post kept sel.memory
  exact ⟨⟨post,sc,sel.system.transfer kept.regs,image,kept.root.trans sel.root,mem,
    by rw [data.debugctl]; exact sel.off⟩,kept,data,out⟩

theorem plan (src : AtDispatchEntry w e sig b j i ip k a)
    (he : EnvValid c6iMetalLayout e) (nr : regRax (traceWith e sig b j).cpu = 31) :
    Resume.PlanCost e sig (Step w e sig) 202 k a
      (History.Scheduled w e sig b j i ip k a 202 (History.pid (traceWith e sig b) j i)) := by
  have cert := getpidAnswer src.origin nr
  apply (follow (sig := sig) (k := k) he src.selected cert (.refl _)).history.weaken
  rintro l c ⟨span,len,sel,keep,data,y,q,mt⟩
  have path := Step.path span
  have atSched := q.atSchedule src.origin mt
  have ans : ScheduledAnswer w e (traceWith e sig b) j i (History.pid (traceWith e sig b) j i) c := by
    refine ⟨sel,data.ordinary src.data,atSched.toAtSchedule,?_,atSched.guards⟩
    intro index hi
    have word := atSched.words index hi
    rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from src.regs] at word
    exact word
  have fr : CallFrame i a.cpu.external c.cpu.external :=
    fun p hp => (mt.mem p hp.2).trans (q.frame p hp.1)
  have dispatch := src.prefixOf (History.Step.path path)
  refine ⟨src,path,len,?_,dispatch,History.Step.conditions path src.conditions sel.ready sel.kernel,
    keep,data,fr⟩
  exact ⟨ans,fun p hp => fr.fromInputs src.frame p ⟨hp.2,hp.1⟩,
    (ans.state i).trans src.origin.runnable,dispatch.current⟩

end Kernel.Proofs.Direct.NetRun.Pid
