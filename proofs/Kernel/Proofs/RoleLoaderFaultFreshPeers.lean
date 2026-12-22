import Kernel.Proofs.RoleLoaderFaultFresh
import Kernel.Proofs.RunGuardAnswerLanding
import Kernel.Proofs.FlowCertAssemblyResourceVisit
import Kernel.Proofs.DwordCompareWriteSwitch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (PeerImage PeerStatus PeerFrame PeerState ResourceBytes UserResources)
open Kernel.Proofs.Direct.Schedule (OutsideTF stackTF)
open SlotModel.Schedule (OutsideRestore mode_nat flagsRam InstallBytes)
open SlotModel.SysTransition (heldOther heldIret restoredOwners poppedOwners OwnerBytes slotNum)
open SlotModel.DwordCompare.Write (Resources)
open ProcessRun (field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {f z a c : PlatformState} {k l t : Nat} {i v : Fin 16} {ret entry sp : Addr} {o : StepObs}

theorem FreshTrapVisit.savedImageFrame (out : FreshTrapVisit w e sig v ret entry sp l f t z)
    (u : Fin 16) :
    Frame (fun p => RoleLoader.SavedRegion u p ∨ FxState.Save.region u p)
      f.cpu.external z.cpu.external := by
  obtain ⟨_,_,y,q,_,_,_,_,_,restore,pop,_,_,_,entered,_⟩ := out
  let P := fun p => RoleLoader.SavedRegion u p ∨ FxState.Save.region u p
  have limits {p : Addr} (hp : P p) :
      0x20d210 + 912*u.val ≤ p.toNat ∧ p.toNat < 0x20d210 + 912*u.val + 744 ∧
      (p.toNat < 0x20d210 + 912*u.val + 688 ∨ 0x20d210 + 912*u.val + 728 ≤ p.toNat) := by
    unfold P RoleLoader.SavedRegion FxState.Save.region Window at hp
    rw [RoleLoader.proc_nat] at hp
    omega
  have fr : Frame P f.cpu.external y.ram := by
    apply restore.frame.mono
    intro p hp
    have := limits hp
    unfold OutsideRestore OutsideTF stackTF Window
    rw [mode_nat]
    simp only [BitVec.reduceToNat]
    by_cases eq : v.val = u.val <;> omega
  have flags : Frame P y.ram q.ram := by
    rw [pop.ram]
    unfold flagsRam
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro p hp lo hi
    have := limits hp
    simp only [BitVec.reduceToNat] at lo hi
    omega
  refine (fr.trans flags).trans (entered.frame.mono ?_)
  intro p hp
  have := limits hp
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

theorem FreshTrapVisit.peerFrame (out : FreshTrapVisit w e sig v ret entry sp l f t z)
    (ne : v ≠ i) : PeerFrame i f.cpu.external z.cpu.external := by
  have fr := out.savedImageFrame i
  refine ⟨?_,fr.mono fun _ hp => .inr hp,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,restore,pop,_,_,_,entered,_⟩ := out
    exact ((heldOther restore ne).trans (heldIret pop i)).trans
      (entered.frame.mono fun _ hp => hp.input)
  intro off word
  have area := InstallBytes.field i (off := off) (len := 8) (by omega)
  apply fr.load
  refine ⟨area.1,area.2.1,?_⟩
  intro p low high
  rw [field_nat i (by omega : off ≤ 912)] at low high
  left
  right
  unfold Window
  rw [RoleLoader.proc_nat]
  omega

theorem FreshTrapVisit.peers (out : FreshTrapVisit w e sig v ret entry sp l f t z)
    (ctx : RoleLoader.Context f.cpu.external v entry sp)
    (owned : SlotModel.Schedule.owner f.cpu.external = (slotNum v).setWidth 32)
    (peers : ∀ u, Transport.live ProcessRun.lm f u →
      PeerImage f.cpu.external u ∧ PeerStatus f.cpu.external u) :
    PeerState v z := by
  have visit := out
  obtain ⟨_,_,_,_,_,_,_,_,_,restore,pop,_,_,_,entered,_⟩ := visit
  have owners := ((restoredOwners restore).trans (poppedOwners pop)).trans
    (entered.frame.mono fun _ hp => hp.input)
  have fp : Inside OwnerBytes 0x20d1f8 4 :=
    ⟨SlotModel.fpuOwner.1,SlotModel.fpuOwner.2.1,fun _ low high => .inr ⟨low,high⟩⟩
  refine ⟨(owners.load (n := 32) fp).trans owned,Registry.launch_reset restore pop entered,
    (PeerImage.loaded ctx).frame (out.savedImageFrame v),?_⟩
  intro u other live
  have keep := out.peerFrame (Ne.symm other)
  obtain ⟨img,status⟩ := peers u (keep.live live)
  exact ⟨img.carry keep,status.frame keep⟩

theorem FreshTrapStep.resources (hw : valid w) (res : Resources a.cpu.external)
    (dma : FlowCert.DmaBacked a.cpu.external) (edge : Edge e sig k a c o)
    (s : FreshTrapStep w e sig k a c o) :
    Resources c.cpu.external ∧ FlowCert.DmaBacked c.cpu.external := by
  have trap : SlotModel.Trap.Checked w e sig k a c o →
      Resources c.cpu.external ∧ FlowCert.DmaBacked c.cpu.external := fun step =>
    ⟨res.trapSwitchSpan (root := none) hw (.snoc (.zero _ _) edge (.inl step)),
      RunService.replay_aperture edge step.replays dma⟩
  rcases s with r | q
  · exact trap r.1.1.1
  · rcases q.step with step | act
    · exact trap step
    · exact ⟨res.control act.1,RunService.replay_aperture edge act.2.1 dma⟩

theorem FreshTrapVisit.resources (out : FreshTrapVisit w e sig v ret entry sp l f t z)
    (hw : valid w) (res : UserResources w f) : UserResources w z := by
  obtain ⟨_,_,_,_,path,_,_,_,_,rest,pop,_,tail,_,entered,_,_,cond,_,_⟩ := out
  have steps : Span e sig (FreshTrapStep w e sig) l f t z :=
    (path.map fun _ _ _ _ _ s => Or.inl s).trans (tail.map fun _ _ _ _ _ s => Or.inr s)
  have back := steps.fold (fun _ y => Resources y.cpu.external ∧ FlowCert.DmaBacked y.cpu.external)
    ⟨res.io,res.dma⟩ fun _ _ _ _ old edge s => FreshTrapStep.resources hw old.1 old.2 edge s
  have fr := (FsRun.TableBytes.popped rest pop).trans
    (entered.frame.mono fun _ hp => hp.records.input)
  exact res.keep (res.tables.of_present fr cond.present) back
    ((ResourceBytes.popped rest pop).trans (entered.frame.mono fun _ hp => hp.records.input))

theorem FreshTrapVisit.tables (out : FreshTrapVisit w e sig v ret entry sp l f t z) :
    UserRun.TableFrame f z := by
  obtain ⟨_,_,_,_,path,_,_,_,_,_,_,_,tail,_⟩ := out
  have steps := path.map (Q := SlotModel.Trap.Checked w e sig) fun _ _ _ _ _ hit => hit.1.1.1
  exact tail.fold (fun _ y => UserRun.TableFrame f y) (SlotModel.Trap.Checked.tables steps)
    fun _ _ _ _ prev _ s => prev.trans s.tables

end Kernel.Proofs.Direct.RunGuardCold
