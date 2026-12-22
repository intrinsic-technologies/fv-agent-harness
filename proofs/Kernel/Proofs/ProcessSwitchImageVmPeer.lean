import Kernel.Proofs.ProcessSwitchImageVmPlan
import Kernel.Proofs.ProcessForkReply
import Kernel.Proofs.FamilyVmPhysEnd

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Peer
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.UserMap (frameBase dir idx)
open Kernel.Proofs.Direct.SlotModel.UserImage (hugeBase)
open Kernel.Proofs.Direct.ProcessSwitch
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c model : PlatformState} {i v : Fin 16} {j k l t n : Nat} {ip p va r : Addr} {o : StepObs}

theorem pageB (ne : v ≠ i) (page : UserState.PageReads v p) : KB i p := by
  have bound := page.1
  unfold BootPT.area at bound
  have hi := i.isLt
  have apart : ¬ Window ((c6iMetalLayout.slotPml4 i).toNat + 3*4096) (64*4096) p := by
    intro leaf
    apply page.2 i ne.symm
    change (c6iMetalLayout.slotPml4 i).toNat ≤ p.toNat ∧
      p.toNat < (c6iMetalLayout.slotPml4 i).toNat + 0x48000
    unfold Window at leaf
    omega
  have low : ¬ (c6iMetalLayout.slotRange i).contains p := by
    intro slot
    have := UserState.slot_high slot
    omega
  refine ⟨?_,⟨?_,?_,apart,low⟩,?_,Inputs.tables page.1⟩
  · unfold SysTransition.OutsideCall Direct.Schedule.OutsideTF Window
    rw [Direct.Schedule.procTF_nat]
    omega
  · unfold Window; omega
  · unfold Window; omega
  · unfold offResult Window
    rw [SysTransition.rax_nat]
    omega

theorem pageU (ne : v ≠ i) (page : UserState.PageReads v p) : KU i p :=
  have h := pageB ne page
  ⟨h.1,⟨h.2.1.1,outside_kept i h.2.1⟩,h.2.2⟩

variable [Kernel.Proofs.NetworkConfig]

theorem mapSlot (hw : valid w) (chk : Selected.MapPhysTickS w e sig model i va t a c o)
    (ne : v ≠ i) : Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external := by
  have tr := chk.1.1.1.1
  refine Selected.traceFrame tr ?_ (fun p hp => (NanoTime.slot_outside hw v p hp).1)
  intro q x mem hq
  have off := NanoTime.slot_outside hw v q hq
  obtain ⟨u,hu,eq,_⟩ := tr.trace.journal mem off.2 off.1.1
  obtain ⟨fb,lo,top⟩ := Selected.frameHigh i va
  have dl := (dir va).isLt
  have il := (idx va).isLt
  have e1 := congrArg BitVec.toNat eq
  have e2 : (frameBase i va + bump u).toNat = (frameBase i va).toNat + u :=
    addr_sum _ _ (by omega)
  have size := (show ∀ s : Fin 16, 2^30 ≤ c6iMetalLayout.slotSize s from by decide) i
  have vis : UserState.Reads v q := .inl hq
  refine vis.visible (.inl (.inr (.inr (.inr ⟨i,ne.symm,?_⟩))))
  change (c6iMetalLayout.slotBase i).toNat ≤ q.toNat ∧
    q.toNat < (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i
  omega

theorem hugeSlot {u : Nat} {m : Ram} (hw : valid w)
    (chk : Selected.MapHugePhysTickS w e sig model i u m t a c o)
    (ne : v ≠ i) : Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external := by
  have tr := chk.1.1.1.1
  refine Selected.traceFrame tr ?_ (fun p hp => (NanoTime.slot_outside hw v p hp).1)
  intro q x mem hq
  have off := NanoTime.slot_outside hw v q hq
  obtain ⟨_,z,hz,eq,_⟩ := tr.trace.journal mem off.2 off.1.1
  have fit := (Direct.UserImage.large_fit i u).mpr chk.2.2.2.2.2.2.2
  obtain ⟨_,⟨_,lo,stop⟩,_⟩ := SlotMap.base2M_geometry i fit
  have lo' : (c6iMetalLayout.slotBase i).toNat ≤ (hugeBase i u).toNat :=
    Nat.le_trans (Nat.le_add_right _ _) lo
  have stop' : (hugeBase i u).toNat + hugePageSize ≤
      (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i := stop
  have bounds : (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i ≤ 2^38 :=
    (c6iMetalLayout_slotBounds i).2.1
  have e1 := congrArg BitVec.toNat eq
  have e2 : (hugeBase i u + bump z).toNat = (hugeBase i u).toNat + z :=
    addr_sum _ _ (by omega)
  have vis : UserState.Reads v q := .inl hq
  refine vis.visible (.inl (.inr (.inr (.inr ⟨i,ne.symm,?_⟩))))
  change (c6iMetalLayout.slotBase i).toNat ≤ q.toNat ∧
    q.toNat < (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i
  omega

structure Step (i : Fin 16) (t : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  tick : VmImage.Tick t a c o
  tables : UserRun.TableFrame a c
  slot : ∀ v, v ≠ i → Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem Step.ofMap (hw : valid w) (h : MapEdge w e sig t a c o)
    (slot : ∀ v, v ≠ i → Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external) :
    Step i t a c o :=
  ⟨.files (h.guarded hw).priv h.files,h.tables,slot⟩

theorem plain (i : Fin 16) (hw : valid w) (edge : Edge e sig t a c o)
    (h : VmLog w e sig model t a c o) : Step i t a c o :=
  .ofMap hw (vmEdge edge h) (fun v _ => h.step.1.slot hw v)

theorem grow (hw : valid w) (edge : Edge e sig t a c o)
    (h : PGrowAll w e sig model i t a c o) : Step i t a c o := by
  rcases h with h | h | h | ⟨_,h⟩
  · exact plain i hw edge (histStepVm (model := model) h)
  · exact plain i hw edge (leafVm (model := model) h)
  · exact plain i hw edge (histVm (model := model) h)
  exact .ofMap hw (mapPhysEdge hw h) (fun _ ne => mapSlot hw h ne)

theorem mmap (hw : valid w) (edge : Edge e sig t a c o)
    (h : PMmapAll w e sig model i t a c o) : Step i t a c o := by
  rcases h with h | h | h | ⟨_,h⟩ | ⟨_,_,h⟩
  · exact plain i hw edge (histStepVm (model := model) h)
  · exact plain i hw edge (PLogR.vm (model := model) h)
  · exact plain i hw edge (histVm (model := model) h)
  · exact .ofMap hw (mapPhysEdge hw h) (fun _ ne => mapSlot hw h ne)
  exact .ofMap hw (mapHugePhysEdge hw h) (fun _ ne => hugeSlot hw h ne)

theorem finish {K : Fin 16 → Addr → Prop}
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i) (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (path : Span e sig (Step i) k a l c)
    (ans : RunGuardCold.AnswerReady w e sig b (Assembly.Slice.UserResources w) i r l c)
    (roles : Frame Direct.ProcessRun.RoleBytes (traceWith e sig b j).cpu.external c.cpu.external)
    (keep : ∀ P : Addr → Prop, (∀ q, P q → K i q) →
      Frame P (traceWith e sig b j).cpu.external c.cpu.external)
    (ctx : ∀ {v p}, v ≠ i → RoleLoader.ContextRegion v p → K i p)
    (pages : ∀ {v p}, v ≠ i → UserState.PageReads v p → K i p) :
    VmImage.Finish w e sig b j i l c := by
  apply VmImage.Finish.answer ans
  intro v ne
  have first := (entry.log.peerReads ne).trans (ProcessFiles.pidReads call.env entry.here.boot.1 pre v)
  constructor
  · intro p hp
    rcases hp.survivor with h | h
    · exact keep (RoleLoader.ContextRegion v) (fun _ hq => ctx ne hq) p h
    refine roles p ⟨v,?_⟩
    unfold Kernel.Proofs.Direct.SlotModel.ProcessRun.Orphan.identity Window at h
    unfold Window
    omega
  refine ⟨?_,keep (FxState.Save.region v) (fun _ hp => ctx ne (.inr (.inl hp)))⟩
  rintro p (slot | page | desc)
  · exact path.fold
      (fun _ z => peek z.cpu.external p = peek (traceWith e sig b j).cpu.external p)
      (first p (.inl slot)) fun _ _ _ _ prev _ h => (h.slot v ne p slot).trans prev
  · exact keep (UserState.PageReads v) (fun _ hq => pages ne hq) p page
  exact path.fold
    (fun _ z => peek z.cpu.external p = peek (traceWith e sig b j).cpu.external p)
    (first p (.inr (.inr desc))) fun _ _ _ _ prev _ h => (h.tables.fields p desc).trans prev

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Peer
