import Kernel.Proofs.ProcessFileRegularCountForkAt
import Kernel.Proofs.ProcessFileRegularCountWait
import Kernel.Proofs.ProcessFileRegularCountPoll
import Kernel.Proofs.ProcessFileBlocksPoll

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysTransition
open SlotModel.Schedule (WakeOutside stateWord roundSlot retrySp)
open RunGuardCold (ParkTick ParkReturn ParkHandler)
open Kernel.Proofs.RegularPoll.Kernel.Proofs.Direct.SlotModel.Borrow.Poll
  (pollStrongZeroXZR pollStrongSlotSR)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

omit [Kernel.Proofs.NetworkConfig] in
private theorem outsideType {i : Fin 16} {m n : Ram} (fr : Frame (WakeOutside i) m n)
    (old : vacant m) : vacant n := by
  intro u high empty
  refine viaPrefix u (fr.mono ?_) old high empty
  intro p hp
  have := inodeAddr_bounds u.isLt
  have := rax_nat i
  have := ProcessRun.field_nat i (off := 688) (by decide)
  unfold prefixBytes Window at hp
  refine ⟨FsRun.Records.input ⟨by omega,by omega⟩,?_⟩
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem scanBoth : ScanFrame both := by
  intro m n fr
  exact stableBoth (fr.mono fun _ h => ⟨(inside h).1,by have := inside h; omega⟩)

theorem rulesBoth : ProcessOutside.ScheduleProof.RowRelation (Carries both) where
  refl := fun _ _ old => old
  trans := fun _ _ first second old => second (first old)
  scan := fun hw step => scanBoth ((step.frame hw).mono fun _ hp => .inr hp)
  wake := fun hw step old => ⟨wake hw step old.1,outsideType step.outside old.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem storeBoth {i : Fin 16} {m n : Ram} (fr : Frame (WakeOutside i) m n)
    (run : stateWord m i = 1) (wait : stateWord n i = 2) (old : both m) : both n :=
  ⟨blockedStore fr run wait old.1,outsideType fr old.2⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem waitBothFields {m n : Ram} {s : Addr} (stack : Direct.FamilyWait4.Stack s)
    (fr : Frame (Kept0 s m) m n) (old : both m)
    (state : ∀ v, stateWord n v = stateWord m v ∨
      (stateWord m v = 3 ∧ stateWord n v = 0)) : both n :=
  ⟨waitFields stack fr old.1 state,throughMeta (fr.mono fun _ h => kept_tables stack (.inl h)) old.2⟩

theorem waitBoth (answer : AfterAnswer both) (park : AfterPark both) :
    CallRow both (fun nr => nr = 24) := by
  refine waitAccount replyBoth storeBoth ?_ answer park
  intro w e i h c hw res old
  have stack : Direct.FamilyWait4.Stack 0x123ff18 := .inl rfl
  obtain ⟨_,_,_,_,_,_,_,⟨_,done,sh⟩,rel,last⟩ := res
  exact waitBothFields stack (waitActual (a := h) (c := c) hw stack done sh last) old
    (waitState (a := h) (c := c) hw stack done sh rel)

theorem pollBoth (answer : AfterAnswer both) (park : AfterPark both) :
    CallRow both (fun nr => nr = 30) := by
  refine pollAccount readBoth replyBoth ?_ storeBoth answer park
  intro i m n fr
  exact stableBoth (fr.mono fun _ hit => pollSupport ⟨by decide,by decide⟩ hit)

theorem retryBoth {nr : Addr} (plans :
    ∀ {w e sig b u ret idle first n flag k x j a},
      ParkHandler w e sig b u ret idle first n flag k x j a →
      procWord (roundSlot first n) x.cpu.external 14 = nr →
      ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkTick w e sig b) m j a
        (fun l c => ParkReturn w e sig b u ret idle flag nr j a m l c ∧
          (both a.cpu.external → both c.cpu.external))) : RetryRow both nr := by
  intro w e sig b u ret idle first n flag k x j a t h number _ le user
  obtain ⟨m,pos,plan⟩ := plans h number
  obtain ⟨l,c,lo,hi,_,actual,out,hold⟩ :=
    ProcessSwitch.byUser plan (fun s => s.1.1.kernel) h.facts.actual h.facts.covered le user
  have carry : Carries both (traceWith e sig b) j l := by
    unfold Carries
    rw [h.facts.actual,actual]
    exact hold
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · exact .inl carry
  exact .inr ⟨m,l,c,by omega,lt,carry,out⟩

theorem retryPollBoth : RetryRow both 30 := by
  apply retryBoth
  intro w e sig b u ret idle first n flag k x j a h nr
  have nz := (ProcessBoundary.family.work.physical.cut h.facts.boot h.facts.covered
    h.facts.seen).2.1.1.1.calibrated.nonzero
  rw [h.facts.actual] at nz
  by_cases zero : roundSlot first n = 0
  · obtain ⟨m,pos,plan⟩ := pollStrongZeroXZR h nr zero nz
    exact ⟨m,pos,(plan.map fun _ _ _ _ _ hit => hit.1.1).weaken fun out => ⟨out.1,stableBoth out.2⟩⟩
  obtain ⟨m,pos,plan⟩ := pollStrongSlotSR h nr zero nz
  exact ⟨m,pos,(plan.map fun _ _ _ _ _ hit => hit.1.1).weaken fun out => ⟨out.1,stableBoth out.2⟩⟩

theorem retryWaitBoth : RetryRow both 24 := by
  apply retryBoth
  intro w e sig b u ret idle first n flag k x j a h nr
  have stack : Direct.FamilyWait4.Stack (retrySp idle) := .inr (retrySp.choice idle)
  by_cases zero : roundSlot first n = 0
  · have hw := h.facts.boot.1
    have act : Transport.active a 0 := by
      unfold Transport.active
      rw [h.kept.root]
      exact h.entry.activeZero zero
    have root (v : Fin 16) (selected : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some v) : v = 0 :=
      Option.some.inj (selected.symm.trans act)
    have dma : ∀ p v, SlotModel.UserCopy.Bulk.slotStores true (roundSlot first n) p v →
        ¬ Direct.HighCert.Dma p := fun p v hit => SlotModel.HighCert.slot_away p v hit
    have nic : ∀ p v, SlotModel.UserCopy.Bulk.slotStores true (roundSlot first n) p v →
        ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := fun _ _ hit => slotNic hw hit
    obtain ⟨m,pos,raw⟩ := waitRetryRaw h nr
    have tk := waitTicksPairedP b (raw.map fun _ _ _ _ _ step => CodeCheck.dropWait step)
      h.facts.available root hw dma nic
    have full := SlotModel.Schedule.carry_prior tk.history h.facts.prior
    refine ⟨m,pos,(full.map fun _ _ _ _ _ hit => hit.2.1.tick).weaken ?_⟩
    rintro l c ⟨⟨path,lo,⟨_,_,⟨⟨_,res⟩,cs⟩⟩,_⟩,prior⟩
    have out := waitParkReturn h (path.map fun _ _ _ _ _ hit => hit.2.1.tick) lo res prior
      (ParkRich.mxcsr (path.map fun _ _ _ _ _ hit => hit.2.1)) (waitOriginAt h res cs)
    refine ⟨out,?_⟩
    intro old
    obtain ⟨_,_,_,_,_,_,_,⟨_,done,sh⟩,rel,last⟩ := res
    exact waitBothFields stack (waitActual (a := a) (c := c) hw stack done sh last) old
      (waitState (a := a) (c := c) hw stack done sh rel)
  obtain ⟨m,pos,plan⟩ := waitParkCaseTypedSKeep h nr (.inl zero)
  refine ⟨m,pos,(plan.map fun _ _ _ _ _ step => step.2.1).weaken ?_⟩
  rintro l c ⟨out,fr⟩
  exact ⟨out,fun old => waitBothFields stack fr old fun v =>
    (out.state v).imp id fun changed => changed.2⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
