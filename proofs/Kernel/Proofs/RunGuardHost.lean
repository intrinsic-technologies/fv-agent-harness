import Kernel.Proofs.RunGuardOffline
import Kernel.Proofs.NicExecHostTicks
import Kernel.Proofs.NicAdminSubmitLaunch
import Kernel.Proofs.NicExecTicks

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions BootPair Registry EntryRestore.Handoff

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y z : PlatformState} {u i k j : Nat}

theorem submitFrame (sent : NicAdmin.Submit.HostStarted w e sig b k y j z) :
    Frame (nicFixed w) y.cpu.external z.cpu.external := by
  obtain ⟨_,_,_,bell,_,_,_,_,last⟩ := sent.sent
  refine Frame.trans (bell.pre.kept.mono ?_) (Frame.trans (bell.frame.mono ?_)
    (last.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩))
  · intro p hp
    have apart := hp.2.2.1
    refine ⟨hp.1,?_,?_,?_⟩
    · change ¬ Window 0x123fd28 48 p
      unfold Window at *
      omega
    · change ¬ Window 0x123fe20 2 p
      unfold Window at *
      omega
    · rintro rfl
      exact apart (by unfold Window; decide)
  · intro p hp
    have apart := hp.2.2.2
    refine ⟨hp.1,?_⟩
    unfold Window at *
    omega

structure HostPoll (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (j : Nat) (z : PlatformState) : Prop where
  reset : ResetAt w e sig b i x
  path : Span e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x j z
  strings : StringStep x z
  tables : UserRun.TableFrame b z
  frame : Frame (nicFixed w) x.cpu.external z.cpu.external
  ramfs : Ramfs.Ready w z.cpu.external
  files : BootFiles w z.cpu.external
  caller : ∃ p l c t, Ramfs.Returned w e sig b p l c ∧ 62 ≤ t ∧ t+10+Paging.cost ≤ l ∧
    BeforeReport w e sig b t j z
  command : ∃ k y, PortCodec.AtHost w e sig b i x k y ∧ k+116 ≤ j ∧
    NicAdmin.Submit.HostStarted w e sig b k y j z

theorem HostPoll.ticks (out : HostPoll w e sig b i x j z) :
    Span e sig (Assembly.Tick w e sig b) 0 b j z :=
  out.reset.ticks.trans (out.path.map fun _ _ _ _ _ step => Assembly.Tick.nicRead step.1)

theorem HostPoll.ready (out : HostPoll w e sig b i x j z) :
    z.cpu.RIP = 0x209e16 ∧ i+337 ≤ j ∧ PC.Before (traceWith e sig b) j ∧
    StringReady z ∧ RunMac.Cursor w e sig b j z ∧ NicAdmin.History w e sig b j z := by
  obtain ⟨_,_,host,late,sent⟩ := out.command
  have early := host.elapsed
  exact ⟨sent.pc,by omega,sent.before,out.strings.ready out.reset.post.strings,sent.cursor,sent.hist⟩

end Kernel.Proofs.Direct.RunGuardCold
