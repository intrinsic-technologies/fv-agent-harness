import Kernel.Proofs.SysCallDup2Keep
import Kernel.Proofs.RunGuardFreshEntry

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall GuardBytes)
open Kernel.Proofs.Direct.Schedule (procTF_nat OutsideTF)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat field_workspace)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def FreshKeep (i : Fin 16) (p : Addr) : Prop :=
  Inputs p ∧ OutsideCall i p ∧
    (p.toNat < 0x211d60 ∨ (0x62a9d8 ≤ p.toNat ∧ p.toNat < 0x62a9ec) ∨ BootPT.area p)

variable {i v : Fin 16} {p : Addr} {m n : Ram}

theorem keep_low (inp : Inputs p) (out : OutsideCall i p) (low : p.toNat < 0x211d60) :
    FreshKeep i p :=
  ⟨inp,out,.inl low⟩

theorem FreshKeep.guards (fr : Frame (FreshKeep i) m n) : Frame GuardBytes m n := by
  apply fr.mono
  intro p hp
  refine keep_low hp.input (hp.outside i) ?_
  rcases hp with cur | ⟨q,field⟩
  · unfold Window at cur; omega
  · unfold Window at field
    have := q.isLt
    omega

theorem FreshKeep.driver (fr : Frame (FreshKeep i) m n) : Frame RunService.DriverWord m n := by
  apply fr.mono
  intro p hp
  have rg := hp.range
  refine ⟨hp.input,?_,.inr (.inl rg)⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem FreshKeep.tables (fr : Frame (FreshKeep i) m n) : Frame BootPT.area m n := by
  apply fr.mono
  intro p hp
  have rg := hp
  unfold BootPT.area at rg
  refine ⟨Direct.Inputs.tables hp,?_,.inr (.inr hp)⟩
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem FreshKeep.fx (fr : Frame (FreshKeep i) m n) (v : Fin 16) :
    Frame (FxState.Save.region v) m n := by
  apply fr.mono
  intro p hp
  unfold FxState.Save.region Window at hp
  rw [FxState.slot_nat] at hp
  have := i.isLt
  have := v.isLt
  refine keep_low (SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)) ?_ (by omega)
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  by_cases lt : i.val ≤ v.val <;> omega

theorem FreshKeep.word (fr : Frame (FreshKeep i) m n) (v : Fin 16) {off k : Nat}
    (lo : 688 ≤ off) (hi : off + k ≤ 776) : Frame (Window (fieldAddr v off).toNat k) m n := by
  have rd := field_workspace v (off := off) (n := k) (by omega)
  apply fr.mono
  intro p hp
  have inp : Inputs p := .inl (rd.2.2 p hp.1 hp.2)
  have := i.isLt
  have := v.isLt
  unfold Window at hp
  rw [field_nat v (by omega : off ≤ 912)] at hp
  refine keep_low inp ?_ (by omega)
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  by_cases lt : i.val ≤ v.val <;> omega

theorem FreshKeep.held (fr : Frame (FreshKeep i) m n) (ne : v ≠ i) :
    Frame (SlotModel.Schedule.HeldBytes v) m n := by
  apply fr.mono
  intro p hp
  have inp := hp.input
  have different : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have := i.isLt
  have := v.isLt
  rcases hp with pt | win
  · have rg := pt
    unfold BootPT.area at rg
    refine ⟨inp,?_,.inr (.inr pt)⟩
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · unfold Window at win
    rw [procTF_nat] at win
    refine keep_low inp ?_ (by omega)
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega

theorem FreshKeep.control (fr : Frame (FreshKeep i) m n) (v : Fin 16) (off : Nat)
    (word : off = 728 ∨ off = 736) :
    memLoad n (fieldAddr v off) 64 = memLoad m (fieldAddr v off) 64 := by
  have rd := field_workspace v (off := off) (n := 8) (by omega)
  apply (FreshKeep.word fr v (off := off) (k := 8) (by omega) (by omega)).load
  exact ⟨rd.1,rd.2.1,fun p lo hi => ⟨lo,hi⟩⟩

theorem FreshKeep.owner (fr : Frame (FreshKeep i) m n) :
    SlotModel.Schedule.owner n = SlotModel.Schedule.owner m := by
  apply fr.load (n := 32)
  refine ⟨SlotModel.fpuOwner.1,SlotModel.fpuOwner.2.1,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at lo hi
  have := i.isLt
  refine keep_low (SlotModel.fpuOwner.2.2 p lo hi).input ?_ (by omega)
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem FreshKeep.mode (fr : Frame (FreshKeep i) m n) (u : Fin 16) :
    memLoad n (SlotModel.Schedule.modeAddr u) 32 = memLoad m (SlotModel.Schedule.modeAddr u) 32 := by
  apply fr.load
  have rd := SlotModel.Schedule.mode_inside u
  refine ⟨rd.1,rd.2.1,?_⟩
  intro p lo hi
  have := i.isLt
  have := u.isLt
  have inp := (rd.2.2 p lo hi).input
  rw [SlotModel.Schedule.mode_nat] at lo hi
  refine keep_low inp ?_ (by omega)
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  by_cases same : u.val = i.val <;> omega

theorem FreshKeep.peers {a d : PlatformState}
    (fr : Frame (FreshKeep i) a.cpu.external d.cpu.external)
    (old : Assembly.Slice.PeerState i a) : Assembly.Slice.PeerState i d := by
  refine old.transfer ((FreshKeep.owner fr).trans old.owned) ((FreshKeep.mode fr i).trans old.mode)
    ⟨(FreshKeep.control fr i 728 (.inl rfl)).trans old.active.root,?_,
      old.active.fx.frame (FreshKeep.fx fr i)⟩ ?_
  · rw [FreshKeep.control fr i 736 (.inr rfl)]
    exact old.active.fsLow
  · intro v ne
    exact ⟨FreshKeep.held fr ne,FreshKeep.fx fr v,fun off word => FreshKeep.control fr v off word⟩

theorem resource_keep (hp : Assembly.Slice.ResourceBytes p) : FreshKeep i p := by
  refine keep_low hp.records.input (hp.call i) ?_
  unfold Assembly.Slice.ResourceBytes Direct.UserAlloc.brkArea Window at hp
  rcases hp with g | ⟨v,h⟩ <;> omega

end Kernel.Proofs.Direct.RunGuardCold.Fresh
