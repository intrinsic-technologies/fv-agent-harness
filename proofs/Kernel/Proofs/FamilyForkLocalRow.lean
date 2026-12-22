import Kernel.Proofs.FamilyForkLocalChosen
import Kernel.Proofs.FamilyForkSuccessReady
import Kernel.Proofs.AssemblyDormantFds
import Kernel.Proofs.FamilyForkCopySavedWords
import Kernel.Proofs.FamilyForkHandoff
import Kernel.Proofs.FamilyForkSuccess
import Kernel.Proofs.FamilyForkSuccessFacts
import Kernel.Proofs.FamilyForkSuccessState
import Kernel.Proofs.FamilyForkSuccessWords
import Kernel.Proofs.FamilyForkTameFiles
import Kernel.Proofs.FamilyForkLocalRefused
import Kernel.Proofs.FamilyForkLocalSave
import Kernel.Proofs.FamilyForkTameVisit
import Kernel.Proofs.AssemblyLeafPlan
import Kernel.Proofs.AssemblyVisitUses

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall OutsideCall GuardBytes ForkNM ForkScratch
  OutsideFork)
open Kernel.Proofs.Direct.SlotModel.Schedule (HeldBytes stateWord)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (fdBytes same_entry)
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Family (ForkRunL ForkOutcomeL ForkPreL PrepL
  forkChosenLocal CopyHandoffWithTrapWords SuccessTameTick)
open Kernel.Proofs.Direct.SlotModel.NetRun.Denial (PendingKept)
open RunGuardCold (ParkLocal ParkEndpoint ParkSlot)
open ProcessRun (RoleBytes)
open Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l n : Nat} {i v : Fin 16} {ip : Addr} {m r : Ram} {q : Addr}

theorem transferPending (src : LaterUser w e sig b k (traceWith e sig b k) i)
    (away : regRax (traceWith e sig b k).cpu ≠ 34 ∧ regRax (traceWith e sig b k).cpu ≠ 35 ∧ regRax (traceWith e sig b k).cpu ≠ 36)
    (atL : traceWith e sig b l = y) (priv : y.cpu.CPL = 0)
    (state : ∀ v, v ≠ i → stateWord (traceWith e sig b k).cpu.external v = 1 →
      stateWord y.cpu.external v = 1)
    (pend : PendingKept i (traceWith e sig b k).cpu.external y.cpu.external) :
    Transfer (traceWith e sig b) k l := by
  rintro v (refused | ⟨wait,other⟩) _
  · exact (refused.2.2.elim (fun h => h.elim away.1 away.2.1) away.2.2).elim
  have ne : v ≠ i := by
    intro eq
    subst v
    exact other ⟨src.user.cpu.ready.slot.user.cpl,src.user.cpu.ready.slot.active⟩
  rw [atL]
  refine ⟨fun active => ?_,fun _ => ⟨state v ne wait.1,pend v ne wait.1 wait.2⟩⟩
  have bad := active.1
  rw [priv] at bad
  contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem frameEndpoint (run : stateWord y.cpu.external i = 1)
    (roles : Frame RoleBytes x.cpu.external y.cpu.external)
    (fds : ∀ v, v ≠ i → Frame (fdBytes v) x.cpu.external y.cpu.external)
    (driver : Frame RunService.DriverWord x.cpu.external y.cpu.external)
    (filter : Frame (Window 0x62a9c0 22) x.cpu.external y.cpu.external) : ParkEndpoint x y := by
  refine ⟨filter,?_,?_⟩
  · have same := MacLog.flag_frame (m := x.cpu.external) (r := y.cpu.external)
      (fun j => driver _ (.inr ⟨j,rfl⟩))
    exact fun up down => up (same.trans down)
  · intro before v dead d
    have ne : v ≠ i := by
      rintro rfl
      change stateWord y.cpu.external v = 0 ∨ stateWord y.cpu.external v = 3 at dead
      rw [run] at dead
      exact (by decide : ¬ ((1 : BitVec 32) = 0 ∨ (1 : BitVec 32) = 3)) dead
    rw [← FsRecovery.entry_number,same_entry (fds v ne) d,FsRecovery.entry_number]
    exact before v (by rw [← (SlotModel.Kill.role_words roles v).1]; exact dead) d

omit [Kernel.Proofs.NetworkConfig] in
theorem nm_fds (ne : v ≠ i) (hq : fdBytes v q) : ForkNM i q := by
  obtain ⟨inp,out⟩ := queued_fds ne hq
  have distinct : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have := i.isLt
  have := v.isLt
  unfold fdBytes Window at hq
  refine ⟨inp,out,?_⟩
  rintro (hw | hr)
  · unfold Window at hw
    omega
  · have := SlotModel.SysTransition.region_nat i hr
    by_cases lt : i.val ≤ v.val <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem nm_driver (hq : RunService.DriverWord q) : ForkNM i q := by
  obtain ⟨inp,out⟩ := queued_driver (i := i) hq
  have rg := hq.range
  have := i.isLt
  refine ⟨inp,out,?_⟩
  rintro (hw | hr)
  · unfold Window at hw
    omega
  · have := SlotModel.SysTransition.region_nat i hr
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem nm_filter (hq : Window 0x62a9c0 22 q) : ForkNM i q := by
  obtain ⟨inp,out⟩ := queued_filter (i := i) hq
  have := i.isLt
  unfold Window at hq
  refine ⟨inp,out,?_⟩
  rintro (hw | hr)
  · unfold Window at hw
    omega
  · have := SlotModel.SysTransition.region_nat i hr
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem of_fds (ne : v ≠ i) (hq : fdBytes v q) : OutsideFork i q := by
  obtain ⟨inp,out⟩ := queued_fds ne hq
  have := v.isLt
  unfold fdBytes Window at hq
  refine ⟨inp,out,?_⟩
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem of_driver (hq : RunService.DriverWord q) : OutsideFork i q := by
  obtain ⟨inp,out⟩ := queued_driver (i := i) hq
  have rg := hq.range
  refine ⟨inp,out,?_⟩
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem of_filter (hq : Window 0x62a9c0 22 q) : OutsideFork i q := by
  obtain ⟨inp,out⟩ := queued_filter (i := i) hq
  unfold Window at hq
  refine ⟨inp,out,?_⟩
  unfold Window
  omega

theorem ForkRunL.checked (he : EnvValid c6iMetalLayout e) (hw : valid w) {t : Nat}
    {a d : PlatformState} {o : StepObs} (edge : Edge e sig t a d o)
    (h : ForkRunL w e sig b i t a d o) :
    StrongTick w e sig b t a d o ∧ RunService.GuardedCpu w e sig t a d o := by
  rcases h with g | g | ⟨c,_,_,g⟩
  · rcases SlotModel.ProcessRun.Family.ForkPreL.ordinary g with pre | leaf
    · have p := SlotModel.SysTransition.Driver.Framed.Prefix.passive (b := b) hw pre
      exact ⟨p.2.1,p.1⟩
    · exact RowLeaf.checked hw leaf
  · rcases g with g | g
    · exact Leaf.checked (P := Kernel.Proofs.Registry.PC.Journal.kept) hw g
    · exact ⟨Schedule.Family.SaveB.strong he edge ⟨⟨g.1.1.1,g.1.1.2.1⟩,g.2⟩ b,
        (Schedule.Family.SaveP.park he hw edge ⟨g.1.1,g.2⟩ b).2.2.2.2.1⟩
  · exact ⟨g.2.2.2.2.1,(g.chosen hw 0).cpu⟩

theorem ForkRunL.effects (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (db : DebugProtection w e sig b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : ForkRunL w e sig b i k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    PassiveEffects VisitInvariant w e sig b k := by
  rcases h with g | g | ⟨c,dz,pn,g⟩
  · rcases SlotModel.ProcessRun.Family.ForkPreL.ordinary g with pre | leaf
    · exact prefixVisitEffects hb db edge pre
    · exact RowLeaf.visitEffects hb edge leaf
  · rcases g with g | g
    · exact Leaf.visitEffects (P := Kernel.Proofs.Registry.PC.Journal.kept) hb edge g
    · exact SaveRx.visitEffects he hb edge g
  · exact SlotModel.ProcessRun.Family.CopyTameTick.visitEffects g hb pn dz

end Kernel.Proofs.Direct.NetRun.DenialVisit
