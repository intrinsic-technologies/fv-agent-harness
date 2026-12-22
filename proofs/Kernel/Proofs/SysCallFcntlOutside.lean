import Kernel.Proofs.ProcessRunExecChecked
import Kernel.Proofs.SysCallFcntlResources
import Kernel.Proofs.SysCallFcntlStages

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall)
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr mode_nat mode_inside HeldBytes)
open Direct.Schedule (OutsideTF procTF_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {i : Fin 16} {m n : Ram}

macro "outside_tac" : tactic => `(tactic|
  (refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> (try unfold OutsideTF) <;> (try unfold Window) <;>
    (try rw [procTF_nat]) <;> (try simp only [BitVec.reduceToNat]) <;> omega))

theorem Outside.tables {q : Addr} (hq : BootPT.area q) : Outside i q := by
  have lo := Sys.area_low hq
  have hi := i.isLt
  have tf := procTF_nat i
  refine ⟨Direct.Inputs.tables hq,?_⟩
  outside_tac

theorem Outside.driver {q : Addr} (hq : RunService.DriverWord q) : Outside i q := by
  have rg := hq.range
  have hi := i.isLt
  have tf := procTF_nat i
  refine ⟨hq.input,?_⟩
  outside_tac

theorem Outside.root {q : Addr} (hq : Window 0x20d010 8 q) : Outside i q := by
  have hi := i.isLt
  have tf := procTF_nat i
  unfold Window at hq
  refine ⟨Kernel.Proofs.Direct.FsRun.Records.input (by unfold Kernel.Proofs.Direct.FsRun.Records; omega),?_⟩
  outside_tac

theorem Outside.procField {q : Addr} (hq : Sys.ProcField q) : Outside i q := by
  obtain ⟨v,win⟩ := hq
  have hv := v.isLt
  have hi := i.isLt
  have tf := procTF_nat i
  unfold Window at win
  refine ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
  outside_tac

theorem Outside.owner (fr : Frame (Outside i) m n) : Schedule.owner n = Schedule.owner m := by
  apply fr.load (n := 32)
  refine ⟨fpuOwner.1,fpuOwner.2.1,?_⟩
  intro p lo hi
  have h := i.isLt
  have tf := procTF_nat i
  simp only [BitVec.reduceToNat] at lo hi
  refine ⟨(fpuOwner.2.2 p lo hi).input,?_⟩
  outside_tac

theorem Outside.controlWord (fr : Frame (Outside i) m n) (u : Fin 16) (off : Nat)
    (word : off = 728 ∨ off = 736) :
    memLoad n (fieldAddr u off) 64 = memLoad m (fieldAddr u off) 64 := by
  have area := field_workspace u (off := off) (n := 8) (by omega)
  apply fr.load
  refine ⟨area.1,area.2.1,?_⟩
  intro p lo hi
  have tf := procTF_nat i
  have iu := u.isLt
  have ii := i.isLt
  rw [field_nat u (by omega : off ≤ 912)] at lo hi
  refine ⟨Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
  outside_tac

theorem Outside.image (fr : Frame (Outside i) m n) (u : Fin 16) :
    Frame (FxState.Save.region u) m n := by
  apply fr.mono
  intro p hp
  have rb := FxState.Save.region_bounds u hp
  have tf := procTF_nat i
  have slot := FxState.slot_nat u
  have iu := u.isLt
  have ii := i.isLt
  unfold FxState.Save.region Window at hp
  refine ⟨Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
  outside_tac

theorem Outside.held (fr : Frame (Outside i) m n) (u : Fin 16) (ne : u ≠ i) :
    Frame (HeldBytes u) m n := by
  apply fr.mono
  intro p hp
  have diff : u.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have tfi := procTF_nat i
  have tfu := procTF_nat u
  have iu := u.isLt
  have ii := i.isLt
  refine ⟨hp.input,?_⟩
  unfold HeldBytes BootPT.area Window at hp
  outside_tac

theorem Outside.modeWord (fr : Frame (Outside i) m n) :
    memLoad n (modeAddr i) 32 = memLoad m (modeAddr i) 32 := by
  apply fr.load (n := 32) (a := modeAddr i)
  refine ⟨(mode_inside i).1,(mode_inside i).2.1,?_⟩
  intro p lo hi
  have tf := procTF_nat i
  have ii := i.isLt
  refine ⟨((mode_inside i).2.2 p lo hi).input,?_⟩
  rw [mode_nat] at lo hi
  outside_tac

theorem Outside.peerFrame (fr : Frame (Outside i) m n) (u : Fin 16) (ne : u ≠ i) :
    Assembly.Slice.PeerFrame u m n :=
  ⟨Outside.held fr u ne,Outside.image fr u,Outside.controlWord fr u⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet
