import Kernel.Proofs.KeyWipeBridgeInstall
import Kernel.Proofs.LoaderBoundaryFramed
import Kernel.Proofs.KeyWipeHandoffRegister
import Kernel.Proofs.KeyWipeBridgeErase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w w' : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
variable {a b b' c d x y z : PlatformState} {i j j' k m n : Nat} {o r : StepObs}

open EntryRestore EntryRestore.Rep

def StagePath (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k u v out => Console.StagingStep e (raiseSignal (sig k) u) v out

def StagePrefix (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Registry.PC.protect (fun k u v out => StagePath e sig k u v out ∧ WipeKernel e sig k u v out)

structure WipeSource (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (online : Bool) (i : Nat) (a : PlatformState) : Prop where
  call : CopyReady w e b online a
  path : Span e sig (StagePrefix e sig) 0 b i a
  segments : UserInstr.Segments a.cpu
  status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) i online
  service : Registry.ServiceInput a.cpu.external
  initial : RoleLoader.Initial w a.cpu.external

theorem WipeSource.ofRoles {root : View} (hb : Booted pin w e b)
    (path : Span e sig (StagePrefix e sig) 0 b i a) (segments : UserInstr.Segments a.cpu)
    (status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) i online)
    (mac : MacLog.At w e sig b i)
    (roles : LoaderBoundary.Arrival w e z (fun t => RoleLoader.ConsoleReady w root t ∧
      Registry.Metadata.Backed t.ram) a) : WipeSource w e sig b online i a := by
  obtain ⟨⟨links,_,t,⟨post,back⟩,mt,fr⟩,strings⟩ := roles
  have live := links.toHigh
  have service := post.service.stable hb.1 fr
  have metadata := Registry.Metadata.frame back (fr.mono fun _ hp => Wipe.stable hp hb.1)
  obtain ⟨_,call,_⟩ := post.call
  have atI := (path.traced (b₀ := b) rfl covered_zero).2.1
  have regs (k : Fin 32) : a.cpu.GPR[k] = t.regs[k] :=
    congrArg (fun g : Regs => g[k]) mt.direct.regs
  exact ⟨⟨hb,live,strings.mapped live service metadata,mt.direct.pc.trans call.pc,
    (regs 4).trans call.sp,(regs 7).trans call.arg,
    ⟨_,Console.Report.Fields.entry atI status.published mac⟩⟩,path,segments,status,
    service,post.initial.stable hb.1 fr⟩

theorem WipeSource.atCall (h : WipeSource w e sig b online i a) :
    traceWith e sig b i = a ∧ CoveredPrefix e sig b i ∧
    Console.PreUser (traceWith e sig b) i ∧ Registry.PC.Before (traceWith e sig b) i ∧
    Journals e sig b i ∧ a.stepNum = i ∧ a.tsc = e.clock.sample i := by
  obtain ⟨cov,atI,checks⟩ := h.path.traced (b₀ := b) rfl covered_zero
  have init := entry h.call.boot
  refine ⟨atI,cov,?_,fun k lt => (checks k (Nat.zero_le _) lt).2,
    fun k lt => (checks k (Nat.zero_le _) lt).1.2.1,?_⟩
  · intro k lt
    rw [(checks k (Nat.zero_le _) lt).1.2.2]
    decide
  · exact h.path.fold (fun k u => u.stepNum = k ∧ u.tsc = e.clock.sample k)
      ⟨init.step,init.ticks⟩ (fun _ _ _ _ prev edge _ => edge.clock prev.1 prev.2)

theorem WipeSource.gate (h : WipeSource w e sig b online i a)
    (run : CopyRun w e sig i a online j c) :
    EraseGate w e sig b online j c := by
  have hw := h.call.boot.1
  obtain ⟨state,cov,pre,prior,journals,_⟩ := h.atCall
  obtain ⟨_,atJ,checks⟩ := run.path.traced state cov
  have cpu := run.path.fold (fun _ t => WipeCpu a.cpu t.cpu) (.refl _)
    (fun _ _ _ _ old _ step => old.trans step.1.cpu.2)
  have handoff : Span e sig (HandoffStep e sig) i a j c :=
    run.path.map fun _ _ _ _ edge chk => chk.1.handoff edge
  have status := Registry.online_through h.status state cov h.call.ready.dma handoff
    (fun _ _ _ _ chk => ⟨chk.quiet.2.2,chk.register⟩) run.done.flag
  refine ⟨run.done.ready,run.done.cur,h.segments.transfer cpu.ds cpu.es cpu.fs cpu.gs,atJ,
    pre.through ?_,h.service.console hw run.done.console run.done.back,run.done.page,status,
    h.initial.console hw run.done.console,prior.through state cov run.path,
    journals.span state run.path (fun step _ => step.1.clean),run.done.sp,run.done.ret⟩
  intro k lo hi
  rw [(checks k lo hi).1.cpu.1]
  decide

theorem WipeSource.plan (h : WipeSource w e sig b online i a) :
    Resume.PlanCost e sig (WipeKernel e sig) 561 i a (EraseGate w e sig b online) := by
  have plan := (h.call.plan sig i).map (Q := WipeKernel e sig) (fun _ _ _ _ _ chk =>
    ⟨chk.1.clean,chk.1.cpu.1⟩)
  exact (plan.weaken fun run => h.gate run).recount copyCost_eq

theorem WipeSource.restore (h : WipeSource w e sig b online i a) :
    Resume.PlanCost e sig (WipeKernel e sig) 2710 i a (WipeRestore w e sig b) :=
  h.plan.bind (m := 2149) fun gate => gate.toRestoreChecked h.call.boot.2.1

end Kernel.Proofs.Direct.KeyHandoff
