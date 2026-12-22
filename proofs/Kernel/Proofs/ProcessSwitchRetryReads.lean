import Kernel.Proofs.ProcessSwitchDispatch
import Kernel.Proofs.PipeRetryFrame
import Kernel.Proofs.UserImageRunActual

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y : PlatformState} {u : Option (Fin 16)} {ret nr : Addr} {o : StepObs}
  {idle flag : Bool} {first n k j l m : Nat} {i v : Fin 16}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

def PeerRegion (i : Fin 16) (p : Addr) : Prop :=
  (c6iMetalLayout.slotRange i).contains p ∨ (DescriptorTables c6iMetalLayout).contains p

def AvoidsPeer (i : Fin 16) (J : Addr → UInt8 → Prop) : Prop :=
  ∀ v, v ≠ i → ∀ p, (c6iMetalLayout.slotRange v).contains p → ∀ d, ¬ J p d

theorem slotAvoids (i : Fin 16) :
    AvoidsPeer i (SlotModel.UserCopy.Bulk.slotStores true i) := by
  rintro v ne p hv d ⟨_,hi⟩
  have dis := c6iMetalLayout_valid.slotsPairwiseDisjoint v i ne
  unfold PhysRange.disjoint at dis
  unfold PhysRange.contains at hi hv
  omega

private theorem pollAvoids (hw : valid w) (i : Fin 16) :
    AvoidsPeer i (SlotModel.Borrow.Poll.pollJ i) := by
  rintro v ne p hv d (ws | copy)
  · exact (SlotModel.NanoTime.slot_outside hw v p hv).2 ws
  exact slotAvoids i v ne p hv d copy

private theorem poolAvoids (w : InitialWorld) (i : Fin 16) :
    AvoidsPeer i (SlotModel.HighCopy.PoolLog w) := by
  rintro v _ p hv d ⟨_,hi⟩
  exact Nat.not_lt.mpr (UserState.slot_high hv).1 hi

private theorem slotJournal {d : Write} (log : SlotModel.HighCert.Journal J d)
    (hw : valid w) (avoid : AvoidsPeer i J) (ne : v ≠ i) (ram : Ram) :
    Frame (c6iMetalLayout.slotRange v).contains ram (d.ram ram) := by
  cases d with
  | none => exact .refl _
  | @store n a x =>
    intro p hp
    apply memStore_getElem?_of_ne
    intro t ht eq
    exact avoid v ne p hp (storedByte x t) (log p _
      ((BusMemory.entry_iff a p x _).mpr ⟨t,ht,eq,rfl⟩)
      (SlotModel.NanoTime.slot_outside hw v p hp).2)

variable [Kernel.Proofs.NetworkConfig]

theorem trapPeers (hw : valid w) (avoid : AvoidsPeer i J)
    (step : SlotModel.HighCert.TrapSecure D J w e sig k x y o) (ne : v ≠ i) :
    Frame (PeerRegion v) x.cpu.external y.cpu.external := by
  rintro p (slot | desc)
  · cases step with
    | issue t _ =>
      obtain ⟨_,issued,svc⟩ := t.bus
      have fr := svc.frame
      rw [issued.ram,(raised_fields (sig k) x).2.2.2.2.1] at fr
      exact (fr p (SlotModel.NanoTime.slot_outside hw v p slot).1.2).trans
        (slotJournal issued.recorded hw avoid ne _ p slot)
    | pause h =>
      exact SlotModel.HighCert.trapFrame h p (SlotModel.NanoTime.slot_outside hw v p slot).1
  exact UserRun.TableFrame.fields step.descriptors p desc

theorem pollPeers (hw : valid w)
    (step : SlotModel.SysTransition.PollEdgeX (SlotModel.Borrow.Poll.pollJ i) w e sig k x y o)
    (ne : v ≠ i) : Frame (PeerRegion v) x.cpu.external y.cpu.external := by
  rcases step with code | code | ⟨phase,_⟩
  · exact trapPeers hw (pollAvoids hw i) code.control.1 ne
  · exact trapPeers hw (pollAvoids hw i) code.control.1 ne
  have stable : Frame (Resume.StableByte w) x.cpu.external y.cpu.external := by
    rcases phase with pause | ⟨_,test⟩
    · exact SlotModel.HighCert.trapFrame pause
    exact test.frame
  exact (UserImage.reads_frame hw stable v).mono fun _ hp =>
    hp.elim Or.inl fun desc => .inr (.inr desc)

theorem parkPeers {P : Check}
    (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (out : ParkReturn w e sig b u ret idle flag nr j a m l y)
    (path : Span e sig P j a l y)
    (keep : ∀ {t c d obs}, P t c d obs → ∀ v, v ≠ roundSlot first n →
      Frame (PeerRegion v) c.cpu.external d.cpu.external)
    (v : Fin 16) (ne : v ≠ roundSlot first n) :
    Frame (UserState.Reads v) a.cpu.external y.cpu.external := by
  have pre := ParkOutside.peer (h.outside.mono fun _ hp => ParkOutside.dispatch idle hp)
    (roundSlot first n)
  have live : Transport.live ProcessRun.lm a (roundSlot first n) :=
    (SlotModel.ProcessRun.Orphan.frame_live (c := a) (.refl _) _).mpr
      (.inr (pre.state.trans h.entry.blocked))
  have fr := path.fold (fun _ c => Frame (PeerRegion v) a.cpu.external c.cpu.external)
    (.refl _) fun _ _ _ _ prev _ step => prev.trans (keep step v ne)
  rintro p (slot | page | desc)
  · exact fr p (.inl slot)
  · exact (out.preserved _ live).held p (.inl page.1)
  exact fr p (.inr desc)

theorem retryPeerPlan (h : ParkHandler w e sig b u ret idle first n flag k x j a) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkTick w e sig b) m j a (fun r y =>
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        j a m r y ∧ ∀ v, v ≠ roundSlot first n →
          Frame (UserState.Reads v) a.cpu.external y.cpu.external) := by
  obtain ⟨_,saved⟩ := h.entry.saved
  have hw := h.facts.boot.1
  have eligible := saved.number
  simp only [Assembly.Slice.RetryNumber, List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with nr | nr | nr | nr | nr | nr
  · obtain ⟨m,pos,plan⟩ := PipeRetry.scalarRetryPlan h (.inl nr)
    exact ⟨m,pos,plan.weaken fun out => ⟨out.1,out.2.peer⟩⟩
  · obtain ⟨m,pos,plan⟩ := PipeRetry.scalarRetryPlan h (.inr nr)
    exact ⟨m,pos,plan.weaken fun out => ⟨out.1,out.2.peer⟩⟩
  · rw [nr]
    obtain ⟨m,pos,plan⟩ := SlotModel.VectorIO.readvParkCaseS0IO h nr
    refine ⟨m,pos,(plan.history.map fun _ _ _ _ _ step => step.2.1).weaken ?_⟩
    rintro l y ⟨path,_,out,_⟩
    exact ⟨out,parkPeers h out path fun step _ ne =>
      trapPeers hw (slotAvoids _) step.1.1.control.1 ne⟩
  · rw [nr]
    obtain ⟨m,pos,plan⟩ := SlotModel.VectorIO.Writev.writevParkCaseS0IO h nr
    refine ⟨m,pos,(plan.history.map fun _ _ _ _ _ step => step.2.1).weaken ?_⟩
    rintro l y ⟨path,_,out,_⟩
    exact ⟨out,parkPeers h out path fun step _ ne =>
      trapPeers hw (poolAvoids w _) step.1.1.control.1 ne⟩
  · rw [nr]
    by_cases zero : roundSlot first n = 0
    · obtain ⟨m,pos,plan⟩ := SlotModel.SysTransition.waitRetryZeroLogged h nr zero
      refine ⟨m,pos,plan.weaken ?_⟩
      rintro l y ⟨out,path⟩
      exact ⟨out,parkPeers h out path fun step _ ne => trapPeers hw (slotAvoids _) step ne⟩
    obtain ⟨m,pos,plan⟩ := SlotModel.SysTransition.waitParkCaseTypedSKeep h nr (.inl zero)
    refine ⟨m,pos,(plan.history.map fun _ _ _ _ _ step => step.2.1).weaken ?_⟩
    rintro l y ⟨path,_,out,_⟩
    exact ⟨out,parkPeers h out path fun step _ ne =>
      trapPeers hw (slotAvoids _) step.1.control.1 ne⟩
  rw [nr]
  have nz := (ProcessBoundary.family.work.physical.cut h.facts.boot h.facts.covered
    h.facts.seen).2.1.1.1.calibrated.nonzero
  rw [h.facts.actual] at nz
  by_cases zero : roundSlot first n = 0
  · obtain ⟨m,pos,plan⟩ := SlotModel.Borrow.Poll.pollStrongZeroXZR h nr zero nz
    refine ⟨m,pos,(plan.history.map fun _ _ _ _ _ step => step.1.1).weaken ?_⟩
    rintro l y ⟨path,_,out,_⟩
    exact ⟨out,parkPeers h out path fun step _ ne => pollPeers hw step.2.drop ne⟩
  obtain ⟨m,pos,plan⟩ := SlotModel.Borrow.Poll.pollStrongSlotSR h nr zero nz
  refine ⟨m,pos,(plan.history.map fun _ _ _ _ _ step => step.1.1).weaken ?_⟩
  rintro l y ⟨path,_,out,_⟩
  exact ⟨out,parkPeers h out path fun step _ ne => pollPeers hw step.2.drop ne⟩

theorem retryPeerByUser (p : ParkEntry w e sig b u ret idle first n flag k x)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t a m r y, k < t ∧ t < r ∧ r ≤ l ∧
      ParkHandler w e sig b u ret idle first n flag k x t a ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        t a m r y ∧ NoDoorbell e sig b k r ∧
      ∀ v, v ≠ roundSlot first n → Frame (UserState.Reads v) x.cpu.external y.cpu.external := by
  obtain ⟨cost,pos,plan⟩ := p.handler
  obtain ⟨t,a,lower,upper,_,_,_,h⟩ := byUser plan (fun s => s.1.kernel)
    p.facts.actual p.facts.covered le user
  obtain ⟨m,len,body⟩ := retryPeerPlan h
  obtain ⟨r,y,lo,hi,_,_,out,frames⟩ := byUser body (fun s => s.1.1.kernel)
    h.facts.actual h.facts.covered upper user
  exact ⟨t,a,m,r,y,by omega,by omega,hi,h,out,NoDoorbell.retry h out,
    fun v ne => (retryDispatchReads h v).trans (frames v ne)⟩

end Kernel.Proofs.Direct.ProcessSwitch
