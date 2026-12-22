import Kernel.Proofs.SysTransitionCheckedRefusal
import Kernel.Proofs.SysTransitionPidContext
import Kernel.Proofs.FlowCertAssemblyResources
import Kernel.Proofs.ProcessRunForkStack

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr mode_nat mode_inside)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {m n : Ram} {i v : Fin 16}

def OutsideFork (i : Fin 16) (q : Addr) : Prop :=
  Inputs q ∧ OutsideCall i q ∧ ¬ Window 0x123fef0 40 q

theorem OutsideFork.owner (fr : Frame (OutsideFork i) m n) :
    SlotModel.Schedule.owner n = SlotModel.Schedule.owner m := by
  apply fr.load (n := 32)
  refine ⟨fpuOwner.1,fpuOwner.2.1,?_⟩
  intro p lo hi
  refine ⟨(fpuOwner.2.2 p lo hi).input,?_,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    simp only [BitVec.reduceToNat] at lo hi
    omega
  · unfold Window
    simp only [BitVec.reduceToNat] at lo hi
    omega

theorem OutsideFork.mode (fr : Frame (OutsideFork i) m n) (u : Fin 16) :
    memLoad n (modeAddr u) 32 = memLoad m (modeAddr u) 32 := by
  apply fr.load
  have rd := mode_inside u
  refine ⟨rd.1,rd.2.1,?_⟩
  intro a lo hi
  refine ⟨(rd.2.2 a lo hi).input,?_,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    rw [mode_nat] at lo hi
    by_cases same : u.val = i.val <;> omega
  · unfold Window
    rw [mode_nat] at lo hi
    omega

theorem OutsideFork.fx (fr : Frame (OutsideFork i) m n) (v : Fin 16) :
    Frame (FxState.Save.region v) m n := by
  apply fr.mono
  intro p hp
  unfold FxState.Save.region Window at hp
  rw [FxState.slot_nat] at hp
  refine ⟨Workspace.input (.inl ⟨by omega,by omega⟩),?_,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases h : i.val ≤ v.val <;> omega
  · unfold Window
    omega

theorem OutsideFork.controlWord (fr : Frame (OutsideFork i) m n) (v : Fin 16)
    (off : Nat) (word : off = 728 ∨ off = 736) :
    memLoad n (fieldAddr v off) 64 = memLoad m (fieldAddr v off) 64 := by
  have rd := field_workspace v (off := off) (n := 8) (by omega)
  apply fr.load
  refine ⟨rd.1,rd.2.1,?_⟩
  intro a lo hi
  refine ⟨.inl (rd.2.2 a lo hi),?_,?_⟩
  · rw [field_nat v (by omega : off ≤ 912)] at lo hi
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases h : i.val ≤ v.val <;> omega
  · rw [field_nat v (by omega : off ≤ 912)] at lo hi
    unfold Window
    omega

theorem OutsideFork.held (fr : Frame (OutsideFork i) m n) (ne : v ≠ i) :
    Frame (Kernel.Proofs.Direct.SlotModel.Schedule.HeldBytes v) m n := by
  apply fr.mono
  intro a ha
  refine ⟨ha.input,?_,?_⟩
  · have different : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
    unfold Kernel.Proofs.Direct.SlotModel.Schedule.HeldBytes Kernel.Proofs.Direct.BootPT.area
      Kernel.Proofs.Direct.Window at ha
    unfold OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Kernel.Proofs.Direct.Window
    rw [Kernel.Proofs.Direct.Schedule.procTF_nat] at ha ⊢
    omega
  · unfold Kernel.Proofs.Direct.SlotModel.Schedule.HeldBytes Kernel.Proofs.Direct.BootPT.area
      Kernel.Proofs.Direct.Window at ha
    unfold Kernel.Proofs.Direct.Window
    rw [Kernel.Proofs.Direct.Schedule.procTF_nat] at ha
    omega

theorem OutsideFork.guards (fr : Frame (OutsideFork i) m n) : Frame GuardBytes m n := by
  apply fr.mono
  intro p hp
  refine ⟨hp.input,hp.outside i,?_⟩
  rcases hp with cur | ⟨j,role⟩ <;> unfold Window at * <;> omega

theorem OutsideFork.tables (fr : Frame (OutsideFork i) m n) : Frame FsRun.TableBytes m n := by
  apply fr.mono
  intro p hp
  have inp := hp.records.input
  refine ⟨inp,hp.call i,?_⟩
  have r := hp.records
  unfold FsRun.Records at r
  unfold Window
  omega

theorem OutsideFork.peers {x y : PlatformState} (h : Assembly.Slice.PeerState i x)
    (fr : Frame (OutsideFork i) x.cpu.external y.cpu.external) :
    Assembly.Slice.PeerState i y := by
  refine h.transfer ((OutsideFork.owner fr).trans h.owned) ((OutsideFork.mode fr i).trans h.mode)
    ⟨(OutsideFork.controlWord fr i 728 (.inl rfl)).trans h.active.root,?_,
      h.active.fx.frame (OutsideFork.fx fr i)⟩
    (fun v ne => ⟨OutsideFork.held fr ne,OutsideFork.fx fr v,
      fun off word => OutsideFork.controlWord fr v off word⟩)
  rw [OutsideFork.controlWord fr i 736 (.inr rfl)]
  exact h.active.fsLow

end Kernel.Proofs.Direct.SlotModel.SysTransition
