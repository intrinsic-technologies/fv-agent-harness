import Kernel.Proofs.ChildVectorWide
import Kernel.Proofs.ProcessPipeVectorPreserve
import Kernel.Proofs.ProcessPipeVectorRowsHeaderLoop
import Kernel.Proofs.FamilyVectorIOFreshRead
import Kernel.Proofs.FamilyVectorIOFreshWrite
import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.SysTransitionStrongPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildData.Vector
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.VectorIO (SegCheck NoDev ReadvDoneS)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Kernel.Proofs.Direct.RunGuardCold.Fresh
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 980000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n l : Nat} {ip : Addr} {i : Fin 16}

private theorem freshSpan {J : Addr → UInt8 → Prop} (base : PlatformState)
    (hw : valid w) (hm : restricted w a.cpu.external)
    (cr : a.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
    (path : Span e sig (SegCheck w e sig (i ≠ 0) J j a) j a l c) :
    Span e sig (RunGuardCold.Fresh.Tick w e sig base) j a l c ∧
    Span e sig (SlotModel.HighCert.TrapSecure NoDev J w e sig) j a l c ∧
    (FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) := by
  refine ⟨?_,path.map fun _ _ _ _ _ hit => hit.1.1.1,
    RunGuardCold.mxcsrSpan path fun hit => hit.1.2.1.1.2⟩
  suffices restricted w c.cpu.external ∧ c.cpu.CR3 = c6iMetalLayout.slotPml4 i ∧
      Span e sig (RunGuardCold.Fresh.Tick w e sig base) j a l c from this.2.2
  refine path.fold (fun s y => restricted w y.cpu.external ∧
    y.cpu.CR3 = c6iMetalLayout.slotPml4 i ∧
    Span e sig (RunGuardCold.Fresh.Tick w e sig base) j a s y) ⟨hm,cr,.zero _ _⟩ ?_
  rintro s y z o ⟨mem,root,prior⟩ edge hit
  have step := hit.1.1.1
  have tame := hit.1.2.1
  have reads : ReadsAt e sig s y := by
    by_cases zero : i = 0
    · apply reads_service
      intro v active
      rw [(SlotModel.Kept.raise y (sig s)).root,root,Direct.Schedule.active_slot] at active
      exact (Option.some.inj active).symm.trans zero
    exact tame.2 zero
  have tick : ParkRich w e sig base s y z o :=
    ⟨⟨⟨step.priv.1,hit.1.1.2,step.run,step.modelReplay mem,.inl step.live.uart⟩,
      trap_guard_at step reads⟩,NonRow.parkStep step hw tame.1.1 hit.2 tame.1.2 dma nic⟩
  exact ⟨step.retain mem,step.kept.root.trans root,
    prior.snoc edge (.inr (.inr ⟨tick.tick,CodeCheck.paired hit⟩))⟩

abbrev ReadEdges (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (j : Nat) (a : PlatformState) :=
  ProcessPipeVector.Rows.Wide.Checks true w e sig (i ≠ 0)
    (SlotModel.UserCopy.Bulk.slotStores true i) i (view a) false j a

theorem freshReadv (scalar : ProcessPipeVector.Rows.Wide.Scalar true)
    (ent : PhysicalEntry LiveQueueVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (arrived : ProcessFiles.Arrived w e sig b k i ip 2 j a) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ReadEdges w e sig i j a) m j a
      (fun t y => Replied w e sig b k i ip t y ∧
        (∀ p, p ≠ i → Frame (UserState.Reads p) a.cpu.external y.cpu.external) ∧
        SlotModel.HighCert.TrapResult NoDev w e a
          (ReadvDoneS w 0x123fda0 0x200cae (view a)) y ∧
        Direct.SysTransition.kernelCode y.cpu.CS) := by
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ := arrived
  obtain ⟨ready,seg,cr,env,fs,pool,_,code⟩ :=
    readvFreshEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨m,pos,plan⟩ := ProcessPipeVector.Rows.Wide.read scalar (C := i ≠ 0) (sig := sig)
    (j := j) call.env cr env id ready seg fs pool code
  refine ⟨m,pos,plan.history.weaken ?_⟩
  rintro l c ⟨path,_,res,cc⟩
  have base := path.map (Q := SegCheck w e sig (i ≠ 0)
    (SlotModel.UserCopy.Bulk.slotStores true i) j a) fun _ _ _ _ _ hit => hit.1.1.1
  obtain ⟨ticks,secure,mx⟩ := freshSpan b ready.world hm (kp.root.trans src.selected.root)
    slotStores_dma (slotStores_nic ready.world) base
  refine ⟨finishAt ent.src call pre src hist rd kp dk fresh hd mt
    (readvEndAt kc ticks secure mx res cc),?_,res,cc⟩
  intro p ne
  have boot : Frame BootPT.area a.cpu.external c.cpu.external :=
    (VectorIO.readvKeptFrame res).mono fun _ hp =>
      bodyUntouched ⟨Direct.Inputs.tables hp,.inr (.inr (.inl hp))⟩
  refine VectorIO.Attributed.userFrame ready.world secure ?_ boot
  rintro q _ ⟨_,own⟩ peer
  have sep := c6iMetalLayout_valid.slotsPairwiseDisjoint p i ne
  unfold PhysRange.disjoint at sep
  unfold PhysRange.contains at own peer
  omega

theorem freshWritev (ent : PhysicalEntry LiveQueueVisits w e sig b k i)
    (call : IssuedCall w e sig b k i n ip)
    (arrived : ProcessFiles.Arrived w e sig b k i ip 3 j a) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig
      (fun t y z o => ChildVector.WideCheck w e sig i j a t y z o ∧
        ∀ f x, ChildVector.Original i x a → ChildVector.WriteSource i f x j a t y z o)
      m j a (fun t y => Replied w e sig b k i ip t y ∧
        (∀ p, Frame (UserState.Reads p) a.cpu.external y.cpu.external) ∧
        VectorIO.Writev.Child.Complete w e i 0x123fda0 0x200cae a t y) := by
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ := arrived
  obtain ⟨ready,seg,cr,env,fs,_,io,code⟩ :=
    writevFreshEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨m,pos,plan⟩ := ChildVector.wide (sig := sig) (u := j)
    call.env cr env (by decide) ready seg fs io code
  refine ⟨m,pos,plan.history.weaken ?_⟩
  rintro l c ⟨path,_,res,cc,quiet⟩
  have base := path.map (Q := SegCheck w e sig (i ≠ 0)
    (SlotModel.HighCopy.PoolLog w) j a) fun _ _ _ _ _ hit => hit.1.1.1
  obtain ⟨ticks,secure,mx⟩ := freshSpan b ready.world hm (kp.root.trans src.selected.root)
    (fun _ _ hp => PoolLog.not_dma hp) (fun _ _ hp => PoolLog.not_nic ready.world hp) base
  refine ⟨finishAt ent.src call pre src hist rd kp dk fresh hd mt
    (writevEndAt kc ticks secure mx res cc),?_,res,cc,quiet⟩
  intro p
  refine VectorIO.Attributed.userFrame ready.world secure ?_
    (writeBootFrame (VectorIO.Writev.writevKeptFrame res))
  rintro q _ ⟨_,hi⟩ hp
  exact (Nat.not_lt_of_le (UserState.slot_high hp).1) hi

end Kernel.Proofs.Direct.ChildData.Vector
