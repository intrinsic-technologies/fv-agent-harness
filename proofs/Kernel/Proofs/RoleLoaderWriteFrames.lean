import Kernel.Proofs.AssemblySliceJoined
import Kernel.Proofs.HighCertBootFrame
import Kernel.Proofs.RoleLoaderBudget
import Kernel.Proofs.ColdGuardRngWriteLayout

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootLayout.PoolSize
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open KeyHandoff
open Assembly.Slice (Installed)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z c : PlatformState} {i j k n : Nat} {o : StepObs} {p : Addr} {up : Bool}
  {m r : Ram}

abbrev Region := Window 0x20d008 8

omit [Kernel.Proofs.NetworkConfig] in
theorem regionInput (hp : Region p) : Inputs p := by
  unfold Region Window at hp
  exact .inr (.inr (.inl (by unfold inData; omega)))

omit [Kernel.Proofs.NetworkConfig] in
theorem nic (hp : Region p) (hw : valid w) : Registry.nicFixed w p := by
  unfold Region Window at hp
  exact Registry.nic_fixed_below hw (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem protectedByte (hp : Region p) : ¬ LoaderBoundary.Workspace p := by
  unfold Region Window at hp
  unfold LoaderBoundary.Workspace LoaderBoundary.Extra Workspace
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem outside (hp : Region p) :
    ¬ Workspace p ∧ ∀ v, ¬ LoaderBoundary.RoleWrites p v := by
  refine ⟨fun old => protectedByte hp (.inl old),?_⟩
  rintro _ ⟨role,hit⟩
  have lo := Nat.le_trans (c6iMetalLayout_slotBounds role.slot).1 hit.1
  unfold Region Window at hp
  omega

theorem pause (hw : valid w) (h : Console.Pause w e sig i x y o) :
    Frame Region x.cpu.external y.cpu.external := by
  cases h with
  | enter _ trip =>
    have fr := Nmi.enter_frame e (raiseSignal (sig i) x)
    rw [(raised_fields (sig i) x).2.2.2.2.1] at fr
    exact (fr.mono fun _ hp => (nic hp hw).1.1).trans
      (trip.enter.frame.mono fun _ hp => (nic hp hw).1.2)
  | @leave k a _ _ _ _ _ trip =>
    have fr := trip.leave.frame
    have eq : (Nmi.restoreCpu e sig k a x).external.ram = x.cpu.external :=
      (raised_fields (sig (k+1)) x).2.2.2.2.1
    rw [eq] at fr
    exact fr.mono fun _ hp => (nic hp hw).1.2

theorem cold (hw : valid w) (pre : Service.Precise w x) (edge : Edge e sig i x y o)
    (s : LoaderBoundary.ColdEvidence w e sig i x y o) :
    Frame Region x.cpu.external y.cpu.external := by
  rcases s.1.1.1.2 with (⟨t,_,iss⟩ | irq) | high
  · have cpu := iss.frame
    have svc := (Service.precise (e := e) (t := t) hw (pre.raise (sig i))
      (cpu.mono fun _ => LoaderBoundary.Workspace.device hw)).1
    obtain ⟨eq,_⟩ := PlatformStepResult.next.inj (iss.uniform.1.retire.symm.trans edge)
    rw [eq] at svc
    rw [(raised_fields (sig i) x).2.2.2.2.1] at cpu
    exact (cpu.mono fun _ => protectedByte).trans (svc.mono fun _ hp => (nic hp hw).1.2)
  · exact pause hw irq
  · exact high.frameOutside (fun _ => outside) (fun _ hp => (nic hp hw).1)

theorem loader (hw : valid w) (pre : Service.Precise w x)
    (hand : LoaderBoundary.AtHandoff w e sig b i x j y) :
    Frame Region x.cpu.external y.cpu.external := by
  refine (hand.span.fold (fun _ u => Service.Precise w u ∧
    Frame Region x.cpu.external u.cpu.external) ⟨pre,.refl _⟩ ?_).2
  intro _ _ _ _ prev edge step
  exact ⟨step.1.1.1.1.2.precise,prev.2.trans (cold hw prev.1 edge step)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem console (hw : valid w) (hp : Region p) : Registry.consoleKeep w p := by
  refine ⟨(nic hp hw).1,?_,?_,?_⟩
  · change ¬ (0xbc3ef0000 ≤ p.toNat ∧ p.toNat < 0xbc3ef1000)
    unfold Region Window at hp
    omega
  all_goals unfold Region Window at hp; unfold Window; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem startup (hp : Region p) : SlotModel.Schedule.StartupBytes p := by
  refine ⟨regionInput hp,?_,?_,?_⟩
  all_goals unfold Region Window at hp
  · unfold SlotModel.Schedule.offStack Window; omega
  · unfold Window; omega
  · unfold Window; omega

omit [Kernel.Proofs.NetworkConfig] in
theorem restore (hp : Region p) (s : Fin 16) : SlotModel.Schedule.OutsideRestore s p := by
  unfold Region Window at hp
  unfold SlotModel.Schedule.OutsideRestore Schedule.OutsideTF Schedule.stackTF Window
  rw [SlotModel.Schedule.mode_nat]
  simp only [BitVec.reduceToNat]
  omega

theorem launch (ret : Registry.FirstLaunch w e sig b up i x j y) :
    Frame Region x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,_,_,_,start,entry⟩ := ret.via
  exact (start.frame.mono fun _ => startup).trans
    (entry.frame.mono fun _ hp => ⟨regionInput hp,restore hp 0⟩)

theorem install (hw : valid w) (pre : Service.Precise w x)
    (out : Installed w e sig b up i x j y) :
    Frame Region x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,_,hand,_,_,_,_,_,_,_,_,_,_,ret,keep,_⟩ := out
  exact (loader hw pre hand).trans ((keep.mono fun _ => console hw).trans (launch ret))

end Kernel.Proofs.Direct.BootLayout.PoolSize
