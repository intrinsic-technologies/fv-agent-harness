import Kernel.Proofs.FamilyExecPreArgvStage
import Kernel.Proofs.FamilyFilesResolveTicks
import Kernel.Proofs.FamilyPathsVisitTicks
import Kernel.Proofs.AssemblyExecLookupPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (TameKernel)
open SlotModel.HighCert (ExecTick)
open SlotModel.FsRun.Resolve (CallTickX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c b : PlatformState} {k j : Nat} {o : StepObs} {i : Fin 16}
  {J : Addr → UInt8 → Prop}

theorem pauseData (hit : KernelInterruption w e sig k a c o) : DataKept a c := by
  cases hit with
  | enter p => exact (dataEnter p.trip.enter p.prepared).2
  | leave p =>
    have enter := (dataEnter p.trip.enter p.prepared).2
    exact ⟨p.data.ds.trans enter.ds.symm,p.data.es.trans enter.es.symm,
      p.data.fs.trans enter.fs.symm,p.data.gs.trans enter.gs.symm,
      p.data.debugctl.trans enter.debugctl.symm⟩

structure ExecEdge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  fresh : RunGuardCold.Fresh.Tick w e sig b k a c o
  tables : UserRun.TableFrame a c
  data : DataKept a c
  prior : UserRun.Prior sig (k+1) c
  mx : FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR
  backing : Direct.HighCert.Backing a.cpu.external c.cpu.external

theorem ExecEdge.low (step : KernelChecked w e sig k a c o)
    (edge : Edge e sig k a c o) (fr : RunGuardCold.Fresh.Tick w e sig b k a c o)
    (mx : c.cpu.MXCSR = a.cpu.MXCSR) : ExecEdge w e sig b k a c o := by
  refine ⟨fr,.kernel step,?_,.kernel step,fun h => mx.symm ▸ h,
    fun p hp => HighCert.replayPresent edge step.replays p hp⟩
  rcases step with pause | ⟨_,issue⟩
  · exact pauseData pause
  · exact issue.data

theorem ExecEdge.high (hw : valid w) (mem : restricted w a.cpu.external)
    (hit : TameKernel StackCopy.PhysKeep J w e sig k a c o)
    (inside : ∀ p v, J p v → SlotModel.Workspace p) : ExecEdge w e sig b k a c o := by
  have strong := TameKernel.strong hit (hit.1.1.modelReplay mem)
    (fun _ hp => .inl (.inl (.inl hp))) b
  obtain ⟨⟨trace,⟨⟨live,_⟩,avoid⟩,skip,mx⟩,_⟩ := hit
  have step := SysTransition.kernel_step (base := b) (D := fun _ => False) (J := J)
    ⟨trace,live⟩ hw (fun p v h hp => avoid p v h (.inl (.inl (.inl hp)))) skip mx
    (fun p v h dma => by
      have rg := (inside p v h).bounds
      unfold Direct.HighCert.Dma at dma
      omega)
    (fun p v h nic => SlotModel.Workspace.device hw nic (inside p v h))
  refine ⟨.inr (.inr ⟨⟨strong.1.1,step.rest,step.roles,step.skip,step.cpu,step.channel⟩,strong.2⟩),
    trace.descriptors,?_,trace.prior,mx,fun _ hp => trace.trace.present hp⟩
  cases trace with
  | issue s => exact s.data
  | pause s => exact pauseData s.slot

theorem execEdge (b : PlatformState) (hw : valid w) (mem : restricted w a.cpu.external)
    (edge : Edge e sig k a c o) (hit : ExecTick w e sig k a c o) : ExecEdge w e sig b k a c o := by
  rcases hit with low | ptr | copy | copy | walk
  · exact .low low.request.kernel edge (.inl (.inr low)) low.mxcsr
  · exact .high hw mem ptr.1 fun _ _ h => h.resolve_right id
  · exact .high hw mem copy.1 fun _ _ h => h.elim
  · exact .high hw mem copy.1 fun _ _ h => h.elim
  · have step := FsRun.Resolve.walkKept walk
    exact .low step.1.kernel edge (FsRun.FamilyFiles.walkFreshTick b hw step) step.1.mxcsr

structure ExecSpan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (a : PlatformState) (k : Nat) (c : PlatformState) : Prop where
  fresh : Span e sig (RunGuardCold.Fresh.Tick w e sig b) j a k c
  tables : UserRun.TableFrame a c
  data : DataKept a c
  prior : UserRun.Prior sig j a → UserRun.Prior sig k c
  mx : FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR
  backing : Direct.HighCert.Backing a.cpu.external c.cpu.external
  memory : restricted w c.cpu.external

theorem execSpan (b : PlatformState) (hw : valid w) (mem : restricted w a.cpu.external)
    (path : Span e sig (ExecTick w e sig) j a k c) : ExecSpan w e sig b j a k c := by
  refine path.fold (ExecSpan w e sig b j a)
    ⟨.zero _ _,Frame.refl _,.refl _,id,id,fun _ hp => hp,mem⟩ ?_
  intro t y z obs prev edge hit
  have next := execEdge b hw prev.memory edge hit
  exact ⟨.snoc prev.fresh edge next.fresh,prev.tables.trans next.tables,prev.data.trans next.data,
    fun _ => next.prior,fun old => next.mx (prev.mx old),fun p hp => next.backing p (prev.backing p hp),
    prev.memory.frame ((next.fresh.park hw).1.1.step.frame.mono fun _ hp => .inr (.inr hp))⟩

theorem ExecSpan.conditions (path : ExecSpan w e sig b j a k c)
    (old : UserRun.Conditions w sig j a) (sel : Selected w e i c) :
    UserRun.Conditions w sig k c :=
  ⟨⟨sel.ready.present,sel.ready.precise⟩,⟨by rw [sel.kernel.ss]; rfl,by rw [sel.kernel.ss]; rfl,
    path.mx old.mxcsr⟩,path.prior old.prior,path.tables.gdt old.gdt⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
