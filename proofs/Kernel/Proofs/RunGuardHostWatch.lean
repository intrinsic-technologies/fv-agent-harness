import Kernel.Proofs.RunGuardHostArmed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions BootPair Registry KeyHandoff NicAdmin.Submit

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d : PlatformState} {i k j l : Nat} {o : StepObs} {Q : Resume.Post}

theorem pollPreserves (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (chk : PollEdge w e sig k x y o) :
    NicExec.CommandKeep e sig k x y o :=
  .writable dma chk.pre.live.quiet.2.2 chk.cpu

structure AdminPrefix (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (z : PlatformState) : Prop where
  ticks : Span e sig (Assembly.Tick w e sig b) 0 b j z
  stage : Span e sig (StagePrefix e sig) 0 b j z
  cpu : WipeCpu b.cpu z.cpu
  before : PC.Before (traceWith e sig b) j

theorem HostPoll.prefixAt (out : HostPoll w e sig b i x j z) (hb : Booted pin w e b) :
    AdminPrefix w e sig b j z :=
  ⟨out.ticks,out.stage hb,out.cpu hb,out.ready.2.2.1⟩

theorem AdminPrefix.read (pre : AdminPrefix w e sig b j z) (hb : Booted pin w e b)
    (path : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) j z l d) :
    AdminPrefix w e sig b l d := by
  obtain ⟨cov,atJ,_⟩ := pre.ticks.traced (b₀ := b) rfl covered_zero
  have before := pre.before.through atJ cov path
  have ring := path.map (Q := NicExec.BeforeConsole) fun _ _ _ _ edge step =>
    step.1.beforeConsole edge
  have obs := (ring.traced atJ cov).2.2
  refine ⟨pre.ticks.trans (path.map fun _ _ _ _ _ step => Assembly.Tick.nicRead step.1),
    ?_,?_,before⟩
  · exact extendStage hb pre.stage path before (fun t lo hi => (obs t lo hi).1)
      (fun step dma bar edge => ⟨step.1.staging hb.1 dma bar edge,Clean.read step.1⟩)
  · exact path.fold (fun _ v => WipeCpu b.cpu v.cpu) pre.cpu
      (fun _ _ _ _ prev edge step => prev.trans (.read edge step.1))

structure HostCut (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (z : PlatformState) (l : Nat) (d : PlatformState) : Prop
    extends AdminPrefix w e sig b l d where
  origin : ∃ i x, HostArmed w e sig b i x j z
  path : Span e sig (PC.protect (PollEdge w e sig)) j z l d
  armed : Armed 0 d
  watch : ∃ n, j = n+1 ∧ HostWatch w e sig b n l d
  prior : NicExec.BeforePost e sig b l d
  clear : RunService.ClearCq d.cpu.external
  tx : EgressRun.BeforeTx e sig b l d

theorem HostArmed.cut (out : HostArmed w e sig b i x j z) (hb : Booted pin w e b)
    (path : Span e sig (PC.protect (PollEdge w e sig)) j z l d) :
    HostCut w e sig b j z l d := by
  obtain ⟨armed,n,idx,watch⟩ := out.through path
  obtain ⟨prior,fr⟩ := out.prior.preserved path fun dma chk => pollPreserves dma chk.1
  have pre := out.toHostPoll.prefixAt hb
  exact ⟨pre.read hb (path.map fun _ _ _ _ _ step => ⟨step.1.pre.read,step.2⟩),
    ⟨i,x,out⟩,path,armed,⟨n,idx,watch⟩,prior,out.clear.frame fr,watch.cursor.beforeTx hb⟩

theorem HostCut.accepted (h : HostCut w e sig b j z l d)
    (ok : NicAdmin.Accepted d.cpu.external (bump (NicAdmin.slot 0)) 0) :
    FlowCert.AdminIdle d.nic.dev ∧ d.nic.dev.resetting = false ∧
    FlowCert.AwaitAttributes (FlowCert.armAdmin d.nic.dev 2) := by
  obtain ⟨_,_,watch⟩ := h.watch
  exact watch.accepted h.armed.polling ok

theorem HostArmed.pollPlan (out : HostArmed w e sig b i x j z) (hb : Booted pin w e b)
    (plan : Resume.Plan e sig (PC.protect (PollEdge w e sig)) j z Q) :
    Resume.Plan e sig (Assembly.Tick w e sig b) j z (fun l d => HostCut w e sig b j z l d ∧ Q l d) := by
  have logged := planPairedWith (w := w)
    (H := Span e sig (PC.protect (PollEdge w e sig)) j z) plan (.zero _ _)
    (fun edge step path => ⟨step.1.pre.read.modelReplay,path.snoc edge step⟩)
  apply (logged.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ step => Assembly.Tick.nicRead step.1.1.pre.read)).weaken
  exact fun result => ⟨out.cut hb result.2,result.1⟩

end Kernel.Proofs.Direct.RunGuardCold
