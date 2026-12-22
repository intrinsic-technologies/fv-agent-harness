import Kernel.Proofs.SlotModelHistoryRule
import Kernel.Proofs.SlotModelHandler

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l n : Nat}
  {a b c : PlatformState} {i : Fin 16} {x : View} {Q : View → Prop}
  {o : StepObs} {s : TraceStates} {owner : FsRun.Owners}

structure Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  request : RequestStep w e sig k a c o
  skip : Registry.PC.skip a
  mxcsr : c.cpu.MXCSR = a.cpu.MXCSR
  files : Frame Registry.fileBytes a.cpu.external c.cpu.external
  control : RunControl a

theorem Step.runEdge (h : Step w e sig k a c o) : RunEdge w e sig k a c o :=
  h.request.kernel.run

theorem Step.modelReplay (h : Step w e sig k a c o) : BootPair.ModelReplay w e sig k a :=
  h.request.modelReplay

theorem Step.channel (h : Step w e sig k a c o) : FsRun.ChannelEdge a c :=
  .of_frame h.skip h.files

theorem Step.advance (h : Step w e sig k (s k) (s (k+1)) o)
    (seen : ∃ j ≤ k, (s j).cpu.CPL = 3)
    (roles : Roles s k) (channels : FsRun.Channels s k owner) :
    Roles s (k+1) ∧ FsRun.Channels s (k+1) owner := by
  have fr : Registry.ChannelFrame s k := .of_frames h.files
    (h.request.guards.mono fun _ hp => .inr hp)
  exact ⟨roles.advance h.request.roles (fun _ eq => (h.skip eq).elim),
    channels.frame_after seen (fun _ => h.skip) fr.same fr.live (fun u _ => fr.original u)⟩

theorem Step.path (path : Span e sig (Step w e sig) k a l c) :
    Span e sig (RequestStep w e sig) k a l c := path.map fun _ _ _ _ _ h => h.request

theorem Step.mxcsrEq (path : Span e sig (Step w e sig) k a l c) :
    c.cpu.MXCSR = a.cpu.MXCSR :=
  path.fold (fun _ z => z.cpu.MXCSR = a.cpu.MXCSR) rfl
    fun _ _ _ _ prev _ h => h.mxcsr.trans prev

theorem Step.roles (path : Span e sig (Step w e sig) k a l c)
    (state : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k)
    (roles : Roles (traceWith e sig b) k) : Roles (traceWith e sig b) l := by
  have steps := (path.traced state cov).2.2
  have le := path.fold (fun j _ => k ≤ j) (Nat.le_refl _) fun _ _ _ _ h _ _ => Nat.le.step h
  clear path
  induction le with
  | refl => exact roles
  | @step j hj ih =>
    have last := steps j hj (Nat.lt_succ_self _)
    exact (ih (fun t lo hi => steps t lo (by omega))).advance last.request.roles
      (fun _ eq => (last.skip eq).elim)

theorem Step.channels (path : Span e sig (Step w e sig) k a l c)
    (state : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k)
    (seen : ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3)
    (roles : Roles (traceWith e sig b) k) (channels : FsRun.Channels (traceWith e sig b) k owner) :
    Roles (traceWith e sig b) l ∧ FsRun.Channels (traceWith e sig b) l owner := by
  have steps := (path.traced state cov).2.2
  have le := path.fold (fun j _ => k ≤ j) (Nat.le_refl _) fun _ _ _ _ h _ _ => Nat.le.step h
  clear path
  induction le with
  | refl => exact ⟨roles,channels⟩
  | @step j hj ih =>
    obtain ⟨r,ch⟩ := ih (fun t lo hi => steps t lo (by omega))
    obtain ⟨u,lt,user⟩ := seen
    exact (steps j hj (Nat.lt_succ_self _)).advance ⟨u,Nat.le_trans lt hj,user⟩ r ch

theorem Step.interrupt (h : KernelInterruption w e sig k a c o) (hw : valid w)
    (no : Registry.PC.skip a) (control : RunControl a) : Step w e sig k a c o := by
  have all := h.stable.mono (Q := Protected) fun p hp => Inputs.stable hw (protectedInput p hp)
  refine ⟨⟨⟨.inl h,.high h.replays ?_⟩,all.mono fun _ hp => .inl hp⟩,
    no,h.mxcsr,(all.mono fun _ hp => .inr hp),control⟩
  intro q v mem
  cases h with
  | enter pause =>
    have hit := perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
      (by decide) (by decide) pause.trip.delivery.stores q v mem
    rw [InterruptFrame.inside] at hit
    omega
  | leave pause =>
    rw [pause.trip.restore.stores] at mem
    contradiction

def Cursor (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Ready w e b ∧ KernelState b ∧ Kept a b ∧ DataKept a b ∧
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
    obtain ⟨guard',eq⟩ := site.original.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      SlotModel.ordinary (op := op) h clear (atSite.symm ▸ site.original) guard'
    have ret : Retirement w e sig k b c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ site.original,guard',tracked,t,issue,svc⟩
    rw [eq] at issue res
    have log := safe (reading e sig op k b)
    have fr := issueFrame issue h.world svc protectedInput log.2
    have chk : RequestStep w e sig k b c o :=
      ⟨⟨.inr ⟨op,ret⟩,SlotModel.LoaderBoundary.beforeStore issue log.1⟩,fr.mono fun _ hp => .inl hp⟩
    exact ⟨n,c,o,rfl,edge,
      ⟨chk,fun hit => site.skip (atSite.symm.trans hit),ret.mxcsrOf site.mxcsr,
        (fr.mono fun _ hp => .inr hp),⟨fun _ => ret.site.bytes.1,h.masked⟩⟩,
      ⟨post,ret.kernel seg,keep.trans ret.kept,data.trans ret.data,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem pauses (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (Step w e sig) (Resume.Eligible sig) (Cursor w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,x,proof,mt⟩ more go
  have ip : inText b.cpu.RIP ∧ Registry.PC.skip b := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have eq : b.cpu.RIP = pc := mt.pc.trans hpc
      unfold Registry.PC.skip
      rw [eq]
      exact ⟨site.original.bytes.1,site.skip⟩
  obtain ⟨d,c,o,r,p⟩ := kernelHandler he h seg.segments ip.1 go
  obtain ⟨same,res⟩ := Kept.resume h p.ready p.trip p.mx
  have no : Registry.PC.skip d := by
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
  exact ⟨_,c,p.trip.detour (Step.interrupt (.enter p) h.world ip.2 ⟨fun _ => ip.1,h.masked⟩)
    (Step.interrupt (.leave p) h.world no entered),
    ⟨p.ready,p.kernel seg,keep.trans same,data.trans p.data,x,proof,mt.trans res⟩,p.consumes⟩

theorem follow (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i a)
    (proof : Safe.Proof n x Q) (mt : Matches x (view a)) :
    Resume.PlanCost e sig (Step w e sig) n k a (fun _ c =>
      SlotModel.Selected w e i c ∧ Kept a c ∧ DataKept a c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have start : Cursor w e a Q n k a := ⟨sel.ready,sel.kernel,.refl _,.refl _,x,proof,mt⟩
  have plan : Resume.PlanCost e sig (Step w e sig) n k a (fun _ c =>
      Ready w e c ∧ KernelState c ∧ Kept a c ∧ DataKept a c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
    refine .segment (Inv := Cursor w e a Q) (G := Resume.Eligible sig)
      (Next := fun n m => n = m+1) (Done := fun n => n = 0) start normal (pauses he)
      id (fun step => step) (fun done => done) ?_
    rintro _ _ _ rfl ⟨post,sc,kept,data,y,fin,my⟩
    cases fin with
    | done out => exact ⟨post,sc,kept,data,y,out,my⟩
  apply plan.history.weaken
  rintro _ c ⟨path,_,post,sc,kept,data,out⟩
  have steps := Step.path path
  have image := post.image sel.image (RequestStep.tables steps)
  have mem := KernelChecked.memory (RequestStep.path steps) sel.ready post kept sel.memory
  exact ⟨⟨post,sc,sel.system.transfer kept.regs,image,kept.root.trans sel.root,mem,
    by rw [data.debugctl]; exact sel.off⟩,kept,data,out⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.History
