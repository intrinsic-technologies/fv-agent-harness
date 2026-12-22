import Kernel.Proofs.FlowCertAssemblyPeerState
import Kernel.Proofs.SysTransitionPidRegistered

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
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

open Direct.Schedule (OutsideTF stackTF)
open SlotModel.Schedule (OutsideRestore mode_nat InstallBytes)
open SlotModel.SysTransition (FastResult heldOther)
variable {ret : Addr}

theorem fastImageFrame (hw : valid w) (out : FastResult w x i ret (view x) y) (v : Fin 16) :
    Frame (fun p => RoleLoader.SavedRegion v p ∨ FxState.Save.region v p)
      x.cpu.external y.cpu.external := by
  obtain ⟨mid,rest,fr⟩ := out.copied hw
  let A := fun p => RoleLoader.SavedRegion v p ∨ FxState.Save.region v p
  have limits {p : Addr} (hp : A p) :
      0x20d210 + 912*v.val ≤ p.toNat ∧ p.toNat < 0x20d210 + 912*v.val + 744 ∧
      (p.toNat < 0x20d210 + 912*v.val + 688 ∨ 0x20d210 + 912*v.val + 728 ≤ p.toNat) := by
    unfold A RoleLoader.SavedRegion FxState.Save.region Kernel.Proofs.Direct.Window at hp
    rw [RoleLoader.proc_nat] at hp
    omega
  have first : Frame A x.cpu.external mid.ram := by
    apply rest.frame.mono
    intro p hp
    have := limits hp
    unfold OutsideRestore OutsideTF stackTF Kernel.Proofs.Direct.Window
    rw [mode_nat]
    simp only [BitVec.reduceToNat]
    by_cases eq : i.val = v.val <;> omega
  refine first.trans (fr.mono ?_)
  intro p hp
  have := limits hp
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

theorem PeerFrame.fast (hw : valid w) (out : FastResult w x i ret (view x) y)
    (other : v ≠ i) : PeerFrame v x.cpu.external y.cpu.external := by
  obtain ⟨_,rest,fr⟩ := out.copied hw
  have keep := fastImageFrame hw out v
  refine ⟨(heldOther rest (Ne.symm other)).trans (fr.mono fun _ hp => hp.input),
    keep.mono fun _ hp => .inr hp,?_⟩
  intro off word
  have area := InstallBytes.field v (off := off) (len := 8) (by omega)
  apply keep.load
  refine ⟨area.1,area.2.1,?_⟩
  intro p lo hi
  rw [ProcessRun.field_nat v (by omega : off ≤ 912)] at lo hi
  left
  right
  unfold Kernel.Proofs.Direct.Window
  rw [RoleLoader.proc_nat]
  omega

theorem PeerState.fast (s : PeerState i x) (hw : valid w)
    (own : SlotModel.FaultDispatch.Owner i x) (out : FastResult w x i ret (view x) y) :
    PeerState i y :=
  s.transfer ((out.owners hw own).2.trans s.owned) (out.reset hw)
    (s.active.frame (fastImageFrame hw out i)) (fun _ ne => PeerFrame.fast hw out ne)

end Kernel.Proofs.Direct.Assembly.Slice
