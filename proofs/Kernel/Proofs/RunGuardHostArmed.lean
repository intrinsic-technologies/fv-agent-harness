import Kernel.Proofs.RunGuardHostStage
import Kernel.Proofs.RunGuardAdminPoll
import Kernel.Proofs.KeyWipeBridgeResetCpu

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions BootPair Registry KeyHandoff NicAdmin.Submit

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y z d : PlatformState} {u i k j l : Nat}

structure HostArmed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (j : Nat) (z : PlatformState) : Prop
    extends HostPoll w e sig b i x j z where
  first : ∃ k y, PortCodec.AtHost w e sig b i x k y ∧ k+116 ≤ j ∧
    Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k y j z ∧ FirstPoll w e sig b k y j z
  prior : NicExec.BeforePost e sig b j z
  clear : RunService.ClearCq z.cpu.external
  ring : InitialRing z

theorem HostPoll.cpu (out : HostPoll w e sig b i x j z) (hb : Booted pin w e b) :
    WipeCpu b.cpu z.cpu :=
  out.path.fold (fun _ v => WipeCpu b.cpu v.cpu) (resetCpu hb out.reset)
    (fun _ _ _ _ prev edge step => prev.trans (.read edge step.1))

theorem HostArmed.through (out : HostArmed w e sig b i x j z)
    (path : Span e sig (PC.protect (PollEdge w e sig)) j z l d) :
    Armed 0 d ∧ ∃ n, j = n+1 ∧ HostWatch w e sig b n l d := by
  obtain ⟨_,_,_,_,_,first⟩ := out.first
  exact first.through path

theorem ResetAt.armedHost (h : ResetAt w e sig b i x) (hb : Booted pin w e b)
    (start : NicExec.AdminStart w e sig u a i x) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 337 i x
      (HostArmed w e sig b i x) := by
  refine (h.post.host hb start.pc).bind (m := 116) ?_
  intro k y host
  obtain ⟨_,_,_,entry,_,_⟩ := host.call.history
  have plan := launchFirstRing hb entry host.call.ready host.count host.call.cursor
    host.prior host.call.admin host.call.events host.call.zero
  apply plan.history.weaken
  rintro j z ⟨steps,late,first,ring⟩
  obtain ⟨p,l,c,t,ret,lo,hi,pre⟩ := host.state
  have frame := submitFrame first.toHostStarted
  have report := pre.report.read (steps.map fun _ _ _ _ _ step => step.1) first.ready frame
  obtain ⟨_,prior,clear⟩ := host.before hb
  obtain ⟨next,kept⟩ := first.signal.beforePost (by decide) prior
  refine ⟨?_,⟨k,y,host,late,steps,first⟩,next,clear.frame kept,ring⟩
  exact ⟨h,host.path.trans steps,host.call.strings.trans first.strings,
    (host.tables hb).trans (frame.mono fun _ => Gdt.fixed hb.1),
    (PortCodec.hostFrame host.call).trans frame,host.ramfs.nic hb.1 frame,host.files.nic hb.1 frame,
    ⟨p,l,c,t,ret,lo,hi,report⟩,k,y,host,late,first.toHostStarted⟩

theorem ResetAt.armedTick (h : ResetAt w e sig b i x) (hb : Booted pin w e b)
    (start : NicExec.AdminStart w e sig u a i x) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b) 337 i x (HostArmed w e sig b i x) :=
  (h.armedHost hb start).map fun _ _ _ _ _ step => Assembly.Tick.nicRead step.1

end Kernel.Proofs.Direct.RunGuardCold
