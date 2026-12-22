import Kernel.Proofs.ScheduleRunIretReady
import Kernel.Proofs.RunServiceSwitch
import Kernel.Proofs.DmaRunDual
import Kernel.Proofs.ScheduleRunParked
import Kernel.Proofs.RunNmiMasked

namespace Kernel.Proofs.Direct.DmaRun.Dual
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Schedule.UserReturn (CheckedReturn Entered DataExit UserStack)
open SlotModel.Schedule (Parked ParkedBytes Restored Popped flagsRam)
open RunService (Unused Managed QuietCpu DriverWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j : Nat} {up : Bool} {caller i : Fin 16}
  {ret ip sp f : Addr} {u v z : View} {pid : BitVec 32} {m : Ram} {o : StepObs}

private theorem flags_frame (ram : Ram) :
    Frame (fun p => ¬ Window 0x123ffe8 8 p) ram (flagsRam ram) :=
  Frame.afterWrite ram 0x123ffe8 (SysTransition.sanitize (memLoad ram 0x123ffe8 64))
    (.refl _) (by decide) fun _ hp lo hi => hp ⟨lo,hi⟩

theorem popped_frame (start : Matches u (view x)) (restore : Restored i ret u v)
    (pop : Popped (flagsRam v.ram) z) (mt : Matches z (view y)) :
    Frame DriverWord x.cpu.external y.cpu.external := by
  intro p hp
  have last := mt.mem p hp.input
  rw [pop.ram] at last
  have safe : ¬ Window 0x123ffe8 8 p := by
    have := hp.range
    unfold Window
    omega
  exact last.trans ((flags_frame v.ram p safe).trans
    ((restore.frame p (hp.outside i)).trans (start.mem p hp.input).symm))

variable [Kernel.Proofs.NetworkConfig]

theorem popped (a : Dual up e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k)
    (path : Span e sig (SlotModel.KernelChecked w e sig) k x j y)
    (start : Matches u (view x)) (restore : Restored i ret u v)
    (pop : Popped (flagsRam v.ram) z) (mt : Matches z (view y))
    (saved : Parked caller pid (pid.setWidth 64) x.cpu.external) :
    Dual up e sig b j y ∧ Parked caller pid (pid.setWidth 64) y.cpu.external ∧
      (i = caller → z.regs[0] = pid.setWidth 64) := by
  have initial : Frame Inputs x.cpu.external u.ram := fun p hp => (start.mem p hp).symm
  have last : Frame Inputs (flagsRam v.ram) y.cpu.external := by
    rw [← pop.ram]
    exact mt.mem
  have old := saved.transfer initial
  refine ⟨?_,?_,?_⟩
  · cases up
    · exact Unused.through a hb path fun q => q.live.quiet.2.2
    have fr := popped_frame start restore pop mt
    exact Managed.kernel a hb cov path (fr.mono fun _ hp => .inl hp)
      fun down => (MacLog.flag_frame fun n => fr _ (.inr ⟨n,rfl⟩)).trans down
  · refine Parked.transfer ?_ last
    apply (old.restored restore).frame
    apply (flags_frame v.ram).mono
    intro p hp
    have := hp.bounds
    unfold Window
    omega
  · intro same
    subst i
    exact (restore.pop_rax pop).trans old.rax

private theorem iret_tick (hit : CheckedReturn w e sig k x y o) :
    QuietCpu e sig k x y o :=
  hit.elim (fun s => .kernel s) fun ctrl => .control ctrl.1 ctrl.2.1

theorem iret (a : Dual up e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k)
    (path : Span e sig (CheckedReturn w e sig) k x j y)
    (mt : Matches u (view x)) (out : Entered i u ip sp y)
    (saved : Parked caller pid (pid.setWidth 64) x.cpu.external) :
    Dual up e sig b j y ∧ Parked caller pid (pid.setWidth 64) y.cpu.external := by
  have fr : Frame Inputs x.cpu.external y.cpu.external :=
    fun p hp => (out.frame p hp).trans (mt.mem p hp).symm
  refine ⟨?_,saved.transfer fr⟩
  cases up
  · exact Unused.through a hb path fun s => (iret_tick s).empty
  · exact Managed.quiet a hb cov path (fun s => iret_tick s) (fr.mono fun _ hp => hp.input)

theorem fresh {l : Nat} {d : PlatformState}
    (a : Dual up e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k)
    (ctx : RoleLoader.Context x.cpu.external i ip sp)
    (saved : Parked caller pid (pid.setWidth 64) x.cpu.external)
    (path : Span e sig (SlotModel.KernelChecked w e sig) k x j y)
    (restore : Restored i 0x2070b2 (view x) v)
    (pop : Popped (flagsRam v.ram) z) (mt : Matches z (view y))
    (last : Span e sig (CheckedReturn w e sig) j y l d)
    (out : Entered i z ip sp d) :
    Dual up e sig b l d ∧ Parked caller pid (pid.setWidth 64) d.cpu.external ∧
    i ≠ caller ∧ regRax d.cpu = 0 := by
  obtain ⟨mid,held,_⟩ := a.popped hb cov path (.refl _) restore pop mt saved
  obtain ⟨post,answer⟩ := mid.iret hb (path.traced a.actual cov).1 last mt out held
  refine ⟨post,answer,?_,out.rax.trans ?_⟩
  · intro same
    subst i
    have one : memLoad x.cpu.external (SlotModel.Schedule.modeAddr caller) 32 = 1 := ctx.mode
    have bad := saved.mode.symm.trans one
    contradiction
  · rw [restore.pop_rax pop]
    exact ctx.words 14 (by decide)

end Kernel.Proofs.Direct.DmaRun.Dual
