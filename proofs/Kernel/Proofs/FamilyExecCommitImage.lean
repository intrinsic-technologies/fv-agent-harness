import Kernel.Proofs.FamilyExecCommitChannels
import Kernel.Proofs.FamilyExecCommitRetain
import Kernel.Proofs.ScheduleRunResourceCleanup
import Kernel.Proofs.ProcessDescriptorsExec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (Regs entryAddr)
open Direct.FsRun (poolWords RuntimeTables Records)
open SlotModel.FsRecovery.Close (Exit)
open Kernel.Proofs.Registry (ChannelState)
open Kernel.Proofs.Registry.PC
open Assembly.Slice (StrongTick CheckedTick UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i : Fin 16} {k l j n : Nat} {ip : Addr} {o : StepObs}
  {x y : View} {rs : Regs} {m : Ram}

def execSweepCost (i : Fin 16) (x : View) : Nat :=
  7 + (FsRecovery.Close.sweepCost
    (FsRecovery.Close.save3 (memStore x.ram 0x123fe98 0x201c26#64)
      0x123fe98 0x123ff10 x.regs[14] (entryAddr i)) true
    (0x123fe98-8-8-8) (0x123fe98-8) i 32 + 4)

omit [Kernel.Proofs.NetworkConfig] in
theorem SweepAt.cost (call : SweepAt i x y) :
    FsRecovery.Close.cost y true 0x123fe98 i = execSweepCost i x := by
  unfold FsRecovery.Close.cost execSweepCost
  rw [call.ram,call.bp,call.r14,call.bx]

def execImageCost (i : Fin 16) (x : View) : Nat := 2 + (execSweepCost i x + 4)

def ExecImageTick (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun k a c o =>
  Journal.Step w e sig k a c o ∨ ∃ U, ExecSweepTick i U w e sig k a c o

theorem ExecImageTick.logged (h : ExecImageTick i w e sig k a c o) :
    Avoid.Logged Kernel.Proofs.Registry.roleBytes w e sig k a c o := by
  rcases h with h | ⟨_,h⟩
  · refine ⟨h.1.kernel,h.1.safe,h.1.roles,h.1.mxcsr,h.1.control,.inr ⟨h.1.safe,?_⟩⟩
    rintro q _ _ ⟨role,row⟩
    have := Kernel.Proofs.Registry.role_below role
    have := BootRows.bounds row
    omega
  · exact h.1.mono fun _ role => .inl role

theorem ExecImageTick.strong (h : ExecImageTick i w e sig k a c o) (base : PlatformState) :
    StrongTick w e sig base k a c o := (ExecImageTick.logged h).strong base

structure AtImageCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (a : PlatformState) (l : Nat) (c : PlatformState) : Prop where
  ready : Ready w e c
  kernel : KernelState c
  kept : Kept a c
  data : DataKept a c
  mx : c.cpu.MXCSR = a.cpu.MXCSR
  channels : ∃ owner, ChannelState (traceWith e sig b) l owner
  fixed : ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) l
  route : ∃ y z t, SweepAt i (view a) y ∧ Exit y true 0x123fe98 0x201c26 i poolWords z ∧
    ImageAt i z t ∧ Matches t (view c)

theorem CommitEntry.imageCall (cut : CommitEntry w e sig b k i ip j a) (other : i ≠ 0) :
    Resume.PlanCost e sig (ExecImageTick i w e sig) (execImageCost i (view a)) j a
      (AtImageCall w e sig b i a) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have handler : KernelHandler w e sig := kernelHandler here.boot.2.1
  obtain ⟨owner,channels⟩ := cut.common.channels
  have ch : ChannelState (traceWith e sig b) j owner :=
    ⟨cut.seen,cut.common.roles,channels⟩
  obtain ⟨_,_,start⟩ := cut.ready
  have lead := Journal.follow (i := j) handler cut.selected.ready cut.selected.kernel
    (callSweep start) (.refl _)
  unfold execImageCost
  apply (lead.history.map (Q := ExecImageTick i w e sig) (fun _ _ _ _ _ h => .inl h)).bind
  rintro j₁ d ⟨before,_,rd,sd,kd,dd,md,y,call,my⟩
  obtain ⟨covD,stateD,_⟩ := before.traced cut.state cut.covered
  have chD := ch.journal cut.state cut.covered before
  have fixD := ProcessDescriptors.Fixed.journal cut.common.fixed cut.seen cut.state cut.covered before
  have sweep := (call.plan (k := j₁) cut.resources.tables handler rd sd my).recount call.cost
  apply (sweep.history.map (Q := ExecImageTick i w e sig)
    (fun _ _ _ _ _ h => .inr ⟨_,h⟩)).bind
  rintro j₂ f ⟨middle,_,rf,sf,kf,df,mf,z,out,mz⟩
  obtain ⟨covF,stateF,_⟩ := middle.traced stateD covD
  have chF := execSweepChannels middle stateD covD other chD my (call.tables cut.resources.tables)
    out mz
  have leJ := SlotModel.FaultDispatch.RolesCut.span_le before
  have leF := SlotModel.FaultDispatch.RolesCut.span_le middle
  have caller := cut.caller.extend leJ
    (BlockFrame.KernelSpan.span cut.state cut.covered before (fun hit => hit.1.kernel.priv.1))
  have fixF := ProcessDescriptors.Fixed.execSweep middle stateD covD fixD chD.seen caller my
    (call.tables cut.resources.tables) out mz
    (fun f hist => cut.excluded f (fun u lt c => hist u (by omega) c))
  have last := Journal.follow (i := j₂) handler rf sf (callImage call out) mz
  apply (last.history.map (Q := ExecImageTick i w e sig) (fun _ _ _ _ _ h => .inl h)).weaken
  rintro l c ⟨tail,_,rc,sc,kc,dc,mc,t,img,mt⟩
  exact ⟨rc,sc,(kd.trans kf).trans kc,(dd.trans df).trans dc,mc.trans (mf.trans md),
    ⟨owner,chF.journal stateF covF tail⟩,
    ProcessDescriptors.Fixed.journal fixF chF.seen stateF covF tail,y,z,t,call,out,img,mt⟩

theorem AtImageCall.callerFrame (h : AtImageCall w e sig b i a l c) :
    Frame ExecCallerBytes a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,call,out,img,mt⟩ := h.route
  exact (img.callerFrame call out).trans (mt.mem.mono fun _ hp => ExecCallerBytes.input hp)

theorem AtImageCall.tables (h : AtImageCall w e sig b i a l c)
    (rt : RuntimeTables w a.cpu.external) : RuntimeTables w c.cpu.external := by
  obtain ⟨_,_,_,call,out,img,mt⟩ := h.route
  exact (img.tables call out rt).frame (mt.mem.mono fun _ hp => Records.input hp)

theorem AtImageCall.payload (h : AtImageCall w e sig b i a l c)
    (saved : ExecSaved rs m a.cpu.external) (src : ExecLoadData a.cpu.external n) :
    ImageCommitStart i (view c) ∧ ExecSaved rs m c.cpu.external ∧
      ExecLoadData c.cpu.external n ∧ ExecSurvivors i a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,call,out,img,mt⟩ := h.route
  exact ⟨img.actual mt,saved.keep ((img.frame call out).trans
      (mt.mem.mono fun _ hp => ExecCommitBytes.input hp)),
    (img.loadData call out src).actual mt,(img.survivors call out).trans (.ofInputs mt.mem)⟩

structure ExecImageVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (i : Fin 16) (j : Nat) (a : PlatformState) (n l : Nat)
    (c : PlatformState) : Prop where
  path : Span e sig (ExecImageTick i w e sig) j a l c
  elapsed : j + execImageCost i (view a) ≤ l
  covered : CoveredPrefix e sig b l
  state : traceWith e sig b l = c
  call : ImageCommitStart i (view c)
  saved : ∃ rs m, ExecSaved rs m c.cpu.external
  src : ExecLoadData c.cpu.external n
  frame : Frame ExecCallerBytes a.cpu.external c.cpu.external
  survivors : ExecSurvivors i (traceWith e sig b k).cpu.external c.cpu.external
  selected : Selected w e i c
  data : UserAccess.OrdinaryData c.cpu
  conditions : UserRun.Conditions w sig l c
  common : Assembly.Commons w e sig b l c
  registered : RunService.Registration e sig b l c
  resources : UserResources w c
  seen : ∃ u ≤ l, (traceWith e sig b u).cpu.CPL = 3

theorem CommitEntry.imagePlan (cut : CommitEntry w e sig b k i ip j a)
    (other : i ≠ 0) (src : ExecPre.InodeSource a.cpu.external n) (ordinary : n ≠ 2) :
    Resume.PlanCost e sig (ExecImageTick i w e sig) (execImageCost i (view a)) j a
      (ExecImageVisit w e sig b k i j a n) := by
  apply (cut.imageCall other).history.weaken
  rintro l c ⟨path,elapsed,h⟩
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have hb := here.boot
  obtain ⟨rs,m,start⟩ := cut.ready
  obtain ⟨call,saved,load,surv⟩ :=
    h.payload (.ofReady start) (.ofReady start src ordinary)
  obtain ⟨cov,eq,_⟩ := path.traced cut.state cut.covered
  have steps := path.map (Q := KernelChecked w e sig) fun _ _ _ _ _ s =>
    (ExecImageTick.logged s).kernel
  have guarded := path.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ _ s =>
    RunService.GuardedCpu.kernel hb.1 (ExecImageTick.logged s).kernel (ExecImageTick.logged s).safe
  have fr := h.callerFrame
  have sel := cut.selected
  have pt : Frame BootPT.area a.cpu.external c.cpu.external :=
    fr.mono fun _ hp => .inr (.inr (.inr (.inl hp)))
  have selected : Selected w e i c :=
    ⟨h.ready,h.kernel,sel.system.transfer h.kept.regs,h.ready.image sel.image pt,
      h.kept.root.trans sel.root,KernelChecked.memory steps sel.ready h.ready h.kept sel.memory,
      by rw [h.data.debugctl]; exact sel.off⟩
  have desc := UserRun.TableFrame.block steps
  have cond : UserRun.Conditions w sig l c :=
    ⟨⟨h.ready.present,h.ready.precise⟩,⟨by rw [h.kernel.ss]; rfl,by rw [h.kernel.ss]; rfl,
      by rw [h.mx]; exact cut.conditions.mxcsr⟩,cut.conditions.prior.block steps,
      desc.gdt cut.conditions.gdt⟩
  obtain ⟨dev,reg⟩ := cut.common.device.guarded hb cut.covered guarded
    (fr.mono fun _ hp => .inr (.inr (.inl hp))) cut.registered
  obtain ⟨owner,ch⟩ := h.channels
  have rt := h.tables cut.resources.tables
  have res := cut.resources.keep (y := c) rt
    (SlotModel.Schedule.resourceKernel hb.1 cut.resources.io cut.resources.dma steps)
    (fr.mono fun _ hp => execResourceBytes hp)
  exact ⟨path,elapsed,cov,eq,call,⟨rs,m,saved⟩,load,fr,cut.survivors.trans surv,selected,
    h.data.ordinary cut.data,cond,⟨ch.roles,⟨owner,ch.channels⟩,rt.files,rt.balanced,rt.ends,
      cut.common.tables.trans desc,selected.memory,dev,h.fixed⟩,reg,res,ch.seen⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
