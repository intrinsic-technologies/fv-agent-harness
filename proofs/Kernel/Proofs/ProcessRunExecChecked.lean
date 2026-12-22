import Kernel.Proofs.ProcessRunExecSwitch
import Kernel.Proofs.AssemblySliceCost
import Kernel.Proofs.AssemblySliceLater
import Kernel.Proofs.FlowCertAssemblyPeerState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep OutsideCall)
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr mode_nat mode_inside HeldBytes)
open Kernel.Proofs.Direct.KeyHandoff (GuardCheck)
open Direct.Schedule (OutsideTF procTF_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

namespace ExecVisit
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n : Nat}
  {b d : PlatformState} {i : Fin 16} {ip : Addr}
variable (v : ExecVisit w e sig b j n i ip l d)
include v

theorem controlWord (u : Fin 16) (off : Nat) (word : off = 728 ∨ off = 736) :
    memLoad d.cpu.external (fieldAddr u off) 64 =
      memLoad (traceWith e sig b j).cpu.external (fieldAddr u off) 64 := by
  have area := field_workspace u (off := off) (n := 8) (by omega)
  apply v.frame.load
  refine ⟨area.1,area.2.1,?_⟩
  intro p lo hi
  have tf := procTF_nat i
  have iu := u.isLt
  rw [field_nat u (by omega : off ≤ 912)] at lo hi
  refine ⟨?_,Workspace.input (.inl ⟨by omega,by omega⟩)⟩
  unfold outsideExec OutsideCall OutsideTF Window
  omega

theorem image (u : Fin 16) :
    Frame (FxState.Save.region u) (traceWith e sig b j).cpu.external d.cpu.external := by
  apply v.frame.mono
  intro p hp
  have rb := FxState.Save.region_bounds u hp
  refine ⟨?_,Workspace.input (.inl ⟨by omega,by omega⟩)⟩
  have tf := procTF_nat i
  have slot := FxState.slot_nat u
  have iu := u.isLt
  unfold FxState.Save.region Window at hp
  unfold outsideExec OutsideCall OutsideTF Window
  omega

theorem held (u : Fin 16) (ne : u ≠ i) :
    Frame (HeldBytes u) (traceWith e sig b j).cpu.external d.cpu.external := by
  apply v.frame.mono
  intro p hp
  refine ⟨?_,hp.input⟩
  have diff : u.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have tfi := procTF_nat i
  have tfu := procTF_nat u
  have iu := u.isLt
  unfold HeldBytes BootPT.area Window at hp
  unfold outsideExec OutsideCall OutsideTF Window
  omega

theorem modeWord :
    memLoad d.cpu.external (modeAddr i) 32 =
      memLoad (traceWith e sig b j).cpu.external (modeAddr i) 32 := by
  apply v.frame.load (n := 32) (a := modeAddr i)
  refine ⟨(mode_inside i).1,(mode_inside i).2.1,?_⟩
  intro p lo hi
  refine ⟨?_,((mode_inside i).2.2 p lo hi).input⟩
  unfold outsideExec OutsideCall OutsideTF Window
  rw [procTF_nat]
  rw [mode_nat] at lo hi
  omega

theorem peerFrame (u : Fin 16) (ne : u ≠ i) :
    Assembly.Slice.PeerFrame u (traceWith e sig b j).cpu.external d.cpu.external :=
  ⟨v.held u ne,v.image u,v.controlWord u⟩

theorem peers (h : Assembly.Slice.PeerState i (traceWith e sig b j)) :
    Assembly.Slice.PeerState i d := by
  refine h.transfer (v.owner.trans h.owned) (v.modeWord.trans h.mode) ?_
    (fun u ne => v.peerFrame u ne)
  refine ⟨(v.controlWord i 728 (.inl rfl)).trans h.active.root,?_,
    h.active.fx.frame (v.image i)⟩
  rw [v.controlWord i 736 (.inr rfl)]
  exact h.active.fsLow

end ExecVisit

end Kernel.Proofs.Direct.SlotModel.ProcessRun
