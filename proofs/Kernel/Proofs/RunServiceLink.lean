import Kernel.Proofs.NicAdminLoadPlan
import Kernel.Proofs.NicBarRetire
import Kernel.Proofs.RunServiceCounters
import Kernel.Proofs.RunServiceRuntime

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure BootRx (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop where
  active : Active e sig b 0 [] k x
  words : Counters x.cpu.external 0

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j : Nat} {pc next : Addr} {op : Form}
  {off : Nat} {src : NicBar.Source}

theorem BootRx.posted (out : NicBar.Posted w e sig b k x j y)
    (zero : memLoad x.cpu.external 0x62a9e8#64 16 = 0) : BootRx e sig b j y := by
  obtain ⟨words,active⟩ := Counters.first out zero
  exact ⟨active,words⟩

theorem BootRx.quiet (a : BootRx e sig b k x)
    (path : Span e sig (NicExec.Quiet w e sig) k x j y)
    (frame : Frame CounterBytes x.cpu.external y.cpu.external) :
    BootRx e sig b j y := by
  obtain ⟨live,run⟩ := a.active
  obtain ⟨⟨extra,next⟩,_⟩ := run.follow path
  exact ⟨⟨live ++ extra,next⟩,a.words.frame frame⟩

theorem BootRx.load (a : BootRx e sig b k x)
    (out : NicAdmin.LoadResult w e sig pc op k x j y) : BootRx e sig b j y := by
  obtain ⟨i,u,o,rfl,path,_,_,step⟩ := out.last
  have frame : Frame CounterBytes x.cpu.external y.cpu.external := out.frame.mono <|
    fun _ hp => Inputs.stable step.before.cpu.world (counter_input hp)
  obtain ⟨live,run⟩ := a.active
  obtain ⟨⟨extra,pre⟩,_⟩ := run.follow (path.map fun _ _ _ _ _ pause => pause.quiet)
  have keep := pre.toScheduled.idle step.edge step.retired (.refl _) (.refl _)
  obtain ⟨⟨more,post⟩,_⟩ := pre.edge step.edge keep
  exact ⟨⟨(live ++ extra) ++ more,post⟩,a.words.frame frame⟩

private theorem BootRx.barOf (a : BootRx e sig b k x)
    (out : NicBar.Result w e sig next off src k x j y) (trigger : off ∈ triggers)
    (guard : (off ≠ Reg.devCtl ∧ off ≠ Reg.rxSqDb ∧ off ≠ Reg.aqDb ∧ off ≠ Reg.mmioRead) ∨
      (off = Reg.aqDb ∧ (let u := traceWith e sig b (j-1)
                        let v := src.value (view u)
                        CommandAt u.nic.dev.adminHead (NicBar.store u.cpu.external Reg.aqDb v) v.toNat))) :
    BootRx e sig b j y := by
  obtain ⟨i,u,o,rfl,path,_,stable,edge,step⟩ := out.last
  obtain ⟨live,run⟩ := a.active
  obtain ⟨⟨extra,pre⟩,_⟩ := run.follow (path.map fun _ _ _ _ _ irq => irq.quiet)
  have keep : Preserves e sig i u y o := by
    rcases guard with safe | ⟨rfl,cmd⟩
    · exact pre.toScheduled.trigger edge step.ram trigger safe
    · apply pre.toScheduled.publish edge step.ram
      rw [Nat.succ_sub_one,pre.actual] at cmd
      exact cmd
  obtain ⟨⟨more,post⟩,_⟩ := pre.edge edge keep
  refine ⟨⟨(live ++ extra) ++ more,post⟩,a.words.frame ?_⟩
  have hw := step.before.cpu.world
  intro p hp
  have input := counter_input hp
  exact (step.frame p (NicBar.regionOutside hw p (.inl (.inr (.inr input))))).trans
    (stable p (Inputs.stable hw input))

theorem BootRx.bar (a : BootRx e sig b k x) (out : NicBar.Result w e sig next off src k x j y)
    (trigger : off ∈ triggers)
    (safe : off ≠ Reg.devCtl ∧ off ≠ Reg.rxSqDb ∧ off ≠ Reg.aqDb ∧ off ≠ Reg.mmioRead) :
    BootRx e sig b j y := a.barOf out trigger (.inl safe)

theorem BootRx.aenq (a : BootRx e sig b k x)
    (out : NicBar.Result w e sig next Reg.aenqHead src k x j y) :
    BootRx e sig b j y := a.bar out (by decide) (by decide)

end Kernel.Proofs.Direct.RunService
