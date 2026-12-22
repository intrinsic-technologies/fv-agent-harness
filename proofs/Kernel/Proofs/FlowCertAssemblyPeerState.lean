import Kernel.Proofs.FlowCertAssemblyPeerStatus
import Kernel.Proofs.AssemblySlicePeerBase

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

open SlotModel.SysTransition (PidVisit PidFresh slotNum)
open SlotModel.Schedule (stateWord modeAddr successor owner)
open ProcessRun (fieldAddr field field_load lm)
open RunGuardCold (FirstStop adminPath)
variable {j t n : Nat} {ip entry sp : Addr} {v : Fin 16}

structure PeerState (i : Fin 16) (x : PlatformState) : Prop where
  owned : owner x.cpu.external = (slotNum i).setWidth 32
  mode : memLoad x.cpu.external (modeAddr i) 32 = 0
  active : PeerImage x.cpu.external i
  peer : ∀ v : Fin 16, v ≠ i → Transport.live lm x v →
    PeerImage x.cpu.external v ∧ PeerStatus x.cpu.external v

theorem PeerFrame.live (f : PeerFrame v x.cpu.external y.cpu.external)
    (now : Transport.live lm y v) : Transport.live lm x v := by
  have same : field x v lm.procStateOff = field y v lm.procStateOff :=
    UInt32.toBitVec_inj.mp ((field_load x v (off := 688) (by decide)).symm.trans
      (f.state.symm.trans (field_load y v (off := 688) (by decide))))
  change field x v lm.procStateOff = 1 ∨ field x v lm.procStateOff = 2
  rw [same]
  exact now

theorem PeerImage.carry {m d : Ram} (src : PeerImage m v) (f : PeerFrame v m d) :
    PeerImage d v := by
  refine ⟨(f.control 728 (.inl rfl)).trans src.root,?_,src.fx.frame f.image⟩
  rw [f.control 736 (.inr rfl)]
  exact src.fsLow

theorem PeerState.transfer (h : PeerState i x)
    (own : owner y.cpu.external = (slotNum i).setWidth 32)
    (mode : memLoad y.cpu.external (modeAddr i) 32 = 0)
    (active : PeerImage y.cpu.external i)
    (fr : ∀ v, v ≠ i → PeerFrame v x.cpu.external y.cpu.external) : PeerState i y := by
  refine ⟨own,mode,active,?_⟩
  intro v other live
  have keep := fr v other
  obtain ⟨img,status⟩ := h.peer v other (keep.live live)
  exact ⟨img.carry keep,status.frame keep⟩

variable [Kernel.Proofs.NetworkConfig]

theorem PeerState.through (h : PeerState i x) (u : User w e sig b k x i)
    (path : Span e sig (UserRun.UserEdge w e sig b i) k x j y) : PeerState i y :=
  h.transfer ((UserRun.UserEdge.fpuOwner path u.cpu).trans h.owned)
    ((UserRun.UserEdge.mode path u.cpu i).trans h.mode)
    (h.active.through u path) (fun _ ne => PeerFrame.user u path ne)

theorem PeerState.pick (h : PeerState i (traceWith e sig b j))
    (src : User w e sig b j (traceWith e sig b j) i)
    (p : PidVisit w e sig b j n i ip k x) : PeerState i x := by
  have q := p.queued
  refine h.transfer (q.owner.trans h.owned) ((q.mode i).trans h.mode)
    ⟨(q.controlWord i 728 (.inl rfl)).trans h.active.root,?_,h.active.fx.frame (q.fx i)⟩
    (fun _ ne => PeerFrame.pick src (.zero _ _) p ne)
  rw [q.controlWord i 736 (.inr rfl)]
  exact h.active.fsLow

theorem PeerState.first (first : Chosen FirstStop w e sig b k x) (hb : Booted pin w e b) :
    PeerState 0 x := by
  obtain ⟨up,_,_,out,_⟩ := first.2.landing
  obtain rfl := out.state
  have boot := installedAtFirst hb (adminPath hb sig) out.launch.first
  have src := first.2.slots
  refine ⟨src.owned,src.restored,boot.image hb .service,?_⟩
  intro v other live
  refine ⟨firstImage hb out.launch.first live,?_⟩
  have state := first.2.first.topology.2.2.1 v
  have small : v.val < 3 := by
    apply Classical.byContradiction
    intro large
    rw [ite_eq_right large] at state
    change field (traceWith e sig b k) v lm.procStateOff = 0 at state
    change field (traceWith e sig b k) v lm.procStateOff = 1 ∨
      field (traceWith e sig b k) v lm.procStateOff = 2 at live
    rw [state] at live
    exact absurd live (by decide)
  rw [ite_eq_left small] at state
  have run : stateWord (traceWith e sig b k).cpu.external v = 1 :=
    (field_load _ v (off := 688) (by decide)).trans (congrArg UInt32.toBitVec state.2)
  rcases (show v = 1 ∨ v = 2 by omega) with rfl | rfl
  · obtain ⟨_,_,ctx,lo,hi⟩ := src.peer
    exact .fresh run ctx lo hi
  · obtain ⟨⟨_,_,_,install⟩,_⟩ := boot
    obtain ⟨_,_,_,_,_,_,input,_,_,_,_,ret,_,_,_,launch,_⟩ := install
    obtain ⟨_,_,_,_,_,_,startup,trace⟩ := launch.via
    have init := input.initial.stable hb.1 ret.frame
    have ctx := (init.context .core).frame
      (startup.frame.mono fun _ hp => SlotModel.Schedule.StartupBytes.context hp)
    exact .fresh run (trace.context ctx (by decide)) (RoleLoader.Role.entryLow .core hb.1)
      (by decide)

theorem PeerState.fresh (h : PeerState i x)
    (visit : PidFresh w e sig b j i entry sp k x l y)
    (saved : FxState.ValidSlot y.cpu.external i)
    (fresh : RoleLoader.Context x.cpu.external (successor i) entry sp) :
    PeerState (successor i) y := by
  have post : PeerImage y.cpu.external (successor i) := by
    obtain ⟨_,_,_,_,_,change,_,restore⟩ := visit.split
    exact (PeerImage.loaded (change.context fresh)).frame
      (restore.savedImageFrame (successor i))
  refine ⟨visit.owned,visit.mode,post,?_⟩
  intro v ne live
  by_cases outgoing : v = i
  · subst v
    have p := visit.pending
    have run : stateWord y.cpu.external i = 1 :=
      (field_load _ i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec p.run)
    have word := (p.held.mono (Q := SlotModel.Schedule.ParkedBytes i)
      fun _ hp => SlotModel.Schedule.HeldBytes.ofParked hp).load
        (n := 32) (SlotModel.Schedule.ParkedBytes.mode i)
    refine ⟨⟨(visit.split.controlWord i 728 (.inl rfl)).trans h.active.root,?_,saved⟩,
      .saved run ⟨word.trans h.mode,_,_,p.words⟩⟩
    rw [visit.split.controlWord i 736 (.inr rfl)]
    exact h.active.fsLow
  · have keep := PeerFrame.visit visit.split outgoing (Ne.symm ne)
    obtain ⟨img,status⟩ := h.peer v outgoing (keep.live live)
    exact ⟨img.carry keep,status.frame keep⟩

end Kernel.Proofs.Direct.Assembly.Slice
