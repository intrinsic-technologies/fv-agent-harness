import Kernel.Proofs.RunGuardPhysicalExitCarry
import Kernel.Proofs.RunGuardPhysicalReturnVisit
import Kernel.Proofs.AssemblyServiceCut

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (ServiceParent)
open SlotModel.Kill (stateWord parentWord fieldEq storeEvent)
open SlotModel.FaultDispatch.OrphanScan.Physical (Action)
open ProcessRun (field fieldAddr field_load RoleBytes role_eq ProcStore RoleStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.structureInstances false

structure ServiceRoles (x y : PlatformState) : Prop where
  parent : ServiceParent x.cpu.external → ServiceParent y.cpu.external
  blocked : ∀ v, field y v 688 = 2 → field x v 688 = 2

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {g x y z : PlatformState} {k l : Nat} {i : Fin 16} {o : StepObs}

theorem ServiceRoles.refl (x : PlatformState) : ServiceRoles x x :=
  ⟨id,fun _ => id⟩

theorem ServiceRoles.trans (a : ServiceRoles x y) (b : ServiceRoles y z) : ServiceRoles x z :=
  ⟨fun p => b.parent (a.parent p),fun v h => a.blocked v (b.blocked v h)⟩

theorem ServiceRoles.frame (fr : Frame RoleBytes x.cpu.external y.cpu.external) :
    ServiceRoles x y :=
  ⟨fun p => p.frame fr,fun v h =>
    Eq.trans (Eq.symm (role_eq fr v (off := 688) (by decide) (by decide))) h⟩

theorem ServiceRoles.stateStore {n : Nat} {a : BitVec n}
    (wr : ProcStore x y i 688 a) (fit : 688 + n/8 ≤ 912)
    (changed : field y i 688 ≠ 2)
    (keep : ServiceParent x.cpu.external → ServiceParent y.cpu.external) :
    ServiceRoles x y := by
  refine ⟨keep,?_⟩
  intro v h
  by_cases eq : i = v
  · subst v; exact (changed h).elim
  exact Eq.trans (Eq.symm (wr.apart (j := v) (t := 688) fit (by decide) (by decide) (.inl eq))) h

theorem ServiceRoles.orphan {irq : Prop} (act : Action e sig k x y irq)
    (before : ZombieBefore e sig k x y) : ServiceRoles x y := by
  rcases act with ⟨_,fr⟩ | ⟨d,allowed,log,fr⟩
  · exact .frame (fr.mono fun _ hp => Registry.PC.Journal.kept_input (.inl hp))
  cases allowed with
  | quiet => exact .frame (fr.mono fun _ hp => Registry.PC.Journal.kept_input (.inl hp))
  | detach v =>
    have wr := (storeEvent (b := x) (c := y) (i := v) (off := 696) (v := 0#32) fr (by decide)).1
    refine ⟨fun old => old.store wr (by decide) ?_,?_⟩
    · intro used
      have st : stateWord y.cpu.external v = stateWord x.cpu.external v :=
        fieldEq (wr.apart (by decide) (by decide) (by decide) (.inr (.inr (by decide)))) (by decide)
      have pp : parentWord y.cpu.external v = 0 :=
        (field_load y v (off := 696) (by decide)).trans
          (congrArg UInt32.toBitVec (ProcStore.dword (d := 0) wr (by decide) (by decide)))
      exact ⟨fun zero => used (st.trans zero),
        fieldEq (wr.apart (by decide) (by decide) (by decide) (.inr (.inr (by decide)))) (by decide),
        .inl pp⟩
    intro t h
    exact Eq.trans (Eq.symm (wr.apart (j := t) (t := 688) (by decide) (by decide) (by decide)
      (.inr (.inr (by decide))))) h
  | release v =>
    have wr := (storeEvent (b := x) (c := y) (i := v) (off := 688) (v := 0#64) fr (by decide)).1
    have zero : field y v 688 = 0 := (RoleStep.release wr).2
    refine .stateStore wr (by decide) (by rw [zero]; decide) fun old => old.store wr (by decide) ?_
    intro used
    exact (used ((field_load y v (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec zero))).elim
  | zombie v =>
    have wr := (storeEvent (b := x) (c := y) (i := v) (off := 688) (v := 3#32) fr (by decide)).1
    have dead := ProcStore.dword (d := 3) wr (by decide) (by decide)
    refine .stateStore wr (by decide) (by rw [dead]; decide) fun old => old.store wr (by decide) ?_
    intro _
    exact ⟨before.zombie v log fr,
      fieldEq (wr.apart (by decide) (by decide) (by decide) (.inr (.inl (by decide)))) (by decide),
      .inr (fieldEq (wr.apart (by decide) (by decide) (by decide) (.inr (.inl (by decide))))
        (by decide))⟩
  | status v code =>
    have addr := ProcessRun.field_nat v (by decide : 720 ≤ 912)
    apply ServiceRoles.frame
    refine Frame.trans ?_ (fr.mono fun _ hp => Registry.PC.Journal.kept_input (.inl hp))
    refine Frame.afterWrite _ (fieldAddr v 720) code (Frame.refl _) (by omega) ?_
    rintro p ⟨t,hit⟩ lo hi
    unfold Window at hit
    by_cases eq : t.val = v.val <;> omega

variable [Kernel.Proofs.NetworkConfig]

theorem ExitReapTick.serviceRoles (s : ExitReapTick w e sig k x y o) (hw : valid w) :
    ServiceRoles x y := by
  cases s with
  | release t => exact .frame (t.control.1.1.1.2.2.mono fun _ hp => .inr (.inl (.inr hp)))
  | unmap t => exact .frame ((t.frame hw).mono fun _ hp => .inl (.inl hp))
  | orphan t => exact .orphan t.action.physical (t.action.zombieBefore t.parents)
  | kernel t => exact .orphan t.action.physical (t.action.zombieBefore t.parents)

theorem TrapReapEvent.serviceRoles (h : TrapReapEvent w e sig g i k x y o) (hw : valid w)
    (before : ZombieBefore e sig k x y) : ServiceRoles x y := by
  cases h with
  | release t => exact .frame (t.control.1.1.1.2.2.mono fun _ hp => .inr (.inl (.inr hp)))
  | unmap t => exact .frame ((t.frame hw).mono fun _ hp => .inl (.inl hp))
  | orphan t => exact .orphan t.action before
  | pop t => exact .frame (t.control.1.1.1.2.2.mono fun _ hp => .inl (.inl hp))
  | scan t => exact .frame ((t.frame hw).mono fun _ hp => .inl (.inl hp))

theorem ReclaimEvent.serviceRoles (h : ReclaimEvent w e sig i k x y o) (hw : valid w)
    (before : ZombieBefore e sig k x y) : ServiceRoles x y := by
  cases h with
  | journal t => exact .frame (t.frame.mono fun _ hp => .inl (.inl hp))
  | release t => exact .frame (t.control.1.1.1.2.2.mono fun _ hp => .inr (.inl (.inr hp)))
  | unmap t => exact .frame ((t.frame hw).mono fun _ hp => .inl (.inl hp))
  | orphan t => exact .orphan t.action before

theorem RankedTick.serviceRoles (h : RankedTick w e sig k x y o) (hw : valid w)
    (before : ZombieBefore e sig k x y) : ServiceRoles x y := by
  cases h with
  | saved t | fresh t =>
    rcases t with step | last
    · exact .frame (step.frame.mono fun _ hp => .inl (.inl hp))
    exact .frame (last.2.stable.mono fun _ hp =>
      Inputs.stable hw (Registry.PC.Journal.kept_input (.inl hp)))
  | reclaim t => exact t.serviceRoles hw before
  | scan t => exact .frame (t.frame.mono fun _ hp => .inl (.inl hp))
  | retry t => exact .frame ((t.frame hw).mono fun _ hp => .inl (.inl hp))
  | install t => exact .frame t.1.1.2.roles

theorem ServiceRoles.exit (hw : valid w) (path : Span e sig (ExitReapTick w e sig) k x l y) :
    ServiceRoles x y :=
  path.fold (fun _ z => ServiceRoles x z) (.refl x)
    fun _ _ _ _ old _ s => old.trans (s.serviceRoles hw)

theorem ServiceRoles.trap (hw : valid w) (path : Span e sig (TrapReapOccupied w e sig g i) k x l y) :
    ServiceRoles x y :=
  path.fold (fun _ z => ServiceRoles x z) (.refl x)
    fun _ _ _ _ old _ s => old.trans (s.1.serviceRoles hw s.2)

theorem ServiceRoles.ranked (hw : valid w) (path : Span e sig (RankedKnown w e sig) k x l y) :
    ServiceRoles x y :=
  path.fold (fun _ z => ServiceRoles x z) (.refl x)
    fun _ _ _ _ old _ s => old.trans (s.tick.serviceRoles hw s.occupied)

end Kernel.Proofs.Direct.RunGuardCold
