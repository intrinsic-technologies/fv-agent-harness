import Kernel.Proofs.FamilyForkFrame

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr mode_nat mode_inside)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {m n : Ram} {i v : Fin 16} {S : Addr → Prop}

structure ScratchAway (S : Addr → Prop) : Prop where
  records : ∀ q : Addr, 0x20d1f0 ≤ q.toNat → q.toNat < 0x210b10 → ¬ S q
  tables : ∀ q : Addr, Direct.BootPT.area q → ¬ S q

def OutsideS (i : Fin 16) (S : Addr → Prop) (q : Addr) : Prop :=
  Inputs q ∧ OutsideCall i q ∧ ¬ S q

theorem OutsideS.owner (away : ScratchAway S) (fr : Frame (OutsideS i S) m n) :
    SlotModel.Schedule.owner n = SlotModel.Schedule.owner m := by
  apply fr.load (n := 32)
  refine ⟨fpuOwner.1,fpuOwner.2.1,?_⟩
  intro p lo hi
  refine ⟨(fpuOwner.2.2 p lo hi).input,?_,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    simp only [BitVec.reduceToNat] at lo hi
    omega
  · simp only [BitVec.reduceToNat] at lo hi
    exact away.records p (by omega) (by omega)

theorem OutsideS.mode (away : ScratchAway S) (fr : Frame (OutsideS i S) m n) (u : Fin 16) :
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
  · rw [mode_nat] at lo hi
    exact away.records a (by omega) (by omega)

theorem OutsideS.fx (away : ScratchAway S) (fr : Frame (OutsideS i S) m n) (v : Fin 16) :
    Frame (FxState.Save.region v) m n := by
  apply fr.mono
  intro p hp
  unfold FxState.Save.region Window at hp
  rw [FxState.slot_nat] at hp
  refine ⟨Workspace.input (.inl ⟨by omega,by omega⟩),?_,away.records p (by omega) (by omega)⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  by_cases h : i.val ≤ v.val <;> omega

theorem OutsideS.controlWord (away : ScratchAway S) (fr : Frame (OutsideS i S) m n) (v : Fin 16)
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
    exact away.records a (by omega) (by omega)

theorem OutsideS.held (away : ScratchAway S) (fr : Frame (OutsideS i S) m n) (ne : v ≠ i) :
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
  · rcases ha with pt | win
    · exact away.tables a pt
    · unfold Kernel.Proofs.Direct.Window at win
      rw [Kernel.Proofs.Direct.Schedule.procTF_nat] at win
      exact away.records a (by omega) (by omega)

theorem OutsideS.peers {x y : PlatformState} (away : ScratchAway S)
    (h : Assembly.Slice.PeerState i x)
    (fr : Frame (OutsideS i S) x.cpu.external y.cpu.external) :
    Assembly.Slice.PeerState i y := by
  refine h.transfer ((OutsideS.owner away fr).trans h.owned) ((OutsideS.mode away fr i).trans h.mode)
    ⟨(OutsideS.controlWord away fr i 728 (.inl rfl)).trans h.active.root,?_,
      h.active.fx.frame (OutsideS.fx away fr i)⟩
    (fun v ne => ⟨OutsideS.held away fr ne,OutsideS.fx away fr v,
      fun off word => OutsideS.controlWord away fr v off word⟩)
  rw [OutsideS.controlWord away fr i 736 (.inr rfl)]
  exact h.active.fsLow

end Kernel.Proofs.Direct.SlotModel.SysTransition
