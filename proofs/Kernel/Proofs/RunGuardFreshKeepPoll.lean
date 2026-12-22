import Kernel.Proofs.RunGuardFreshKeep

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

def CallerPrivate (i : Fin 16) (p : Addr) : Prop := Window (0x20d210 + 912*i.val + 768) 136 p

def FreshKeepW (i : Fin 16) (p : Addr) : Prop := FreshKeep i p ∧ ¬ CallerPrivate i p

variable {i v : Fin 16} {p : Addr} {m n : Ram}

theorem FreshKeepW.guards (fr : Frame (FreshKeepW i) m n) : Frame GuardBytes m n := by
  apply fr.mono
  intro p hp
  refine ⟨?_,?_⟩
  · refine keep_low hp.input (hp.outside i) ?_
    rcases hp with cur | ⟨q,field⟩
    · unfold Window at cur; omega
    · unfold Window at field
      have := q.isLt
      omega
  · have := i.isLt
    unfold CallerPrivate Window
    rcases hp with cur | ⟨q,field⟩
    · unfold Window at cur; omega
    · unfold Window at field
      have := q.isLt
      omega

theorem FreshKeepW.driver (fr : Frame (FreshKeepW i) m n) : Frame RunService.DriverWord m n := by
  apply fr.mono
  intro p hp
  have rg := hp.range
  refine ⟨⟨hp.input,?_,.inr (.inl rg)⟩,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · have := i.isLt
    unfold CallerPrivate Window
    omega

theorem FreshKeepW.tables (fr : Frame (FreshKeepW i) m n) : Frame BootPT.area m n := by
  apply fr.mono
  intro p hp
  have rg := hp
  unfold BootPT.area at rg
  refine ⟨⟨Direct.Inputs.tables hp,?_,.inr (.inr hp)⟩,?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · have := i.isLt
    unfold CallerPrivate Window
    omega

theorem FreshKeepW.fx (fr : Frame (FreshKeepW i) m n) (v : Fin 16) :
    Frame (FxState.Save.region v) m n := by
  apply fr.mono
  intro p hp
  unfold FxState.Save.region Window at hp
  rw [FxState.slot_nat] at hp
  have := i.isLt
  have := v.isLt
  refine ⟨keep_low (SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)) ?_ (by omega),?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases lt : i.val ≤ v.val <;> omega
  · unfold CallerPrivate Window
    by_cases lt : i.val ≤ v.val <;> omega

theorem FreshKeepW.word (fr : Frame (FreshKeepW i) m n) (v : Fin 16) {off k : Nat}
    (lo : 688 ≤ off) (hi : off + k ≤ 768) : Frame (Window (fieldAddr v off).toNat k) m n := by
  have rd := field_workspace v (off := off) (n := k) (by omega)
  apply fr.mono
  intro p hp
  have inp : Inputs p := .inl (rd.2.2 p hp.1 hp.2)
  have := i.isLt
  have := v.isLt
  unfold Window at hp
  rw [field_nat v (by omega : off ≤ 912)] at hp
  refine ⟨keep_low inp ?_ (by omega),?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases lt : i.val ≤ v.val <;> omega
  · unfold CallerPrivate Window
    by_cases lt : i.val ≤ v.val <;> omega

theorem FreshKeepW.held (fr : Frame (FreshKeepW i) m n) (ne : v ≠ i) :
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
    refine ⟨⟨inp,?_,.inr (.inr pt)⟩,?_⟩
    · unfold OutsideCall OutsideTF Window
      rw [procTF_nat]
      omega
    · unfold CallerPrivate Window
      omega
  · unfold Window at win
    rw [procTF_nat] at win
    refine ⟨keep_low inp ?_ (by omega),?_⟩
    · unfold OutsideCall OutsideTF Window
      rw [procTF_nat]
      omega
    · unfold CallerPrivate Window
      by_cases lt : i.val ≤ v.val <;> omega

theorem FreshKeepW.control (fr : Frame (FreshKeepW i) m n) (v : Fin 16) (off : Nat)
    (word : off = 728 ∨ off = 736) :
    memLoad n (fieldAddr v off) 64 = memLoad m (fieldAddr v off) 64 := by
  have rd := field_workspace v (off := off) (n := 8) (by omega)
  apply (FreshKeepW.word fr v (off := off) (k := 8) (by omega) (by omega)).load
  exact ⟨rd.1,rd.2.1,fun p lo hi => ⟨lo,hi⟩⟩

theorem FreshKeepW.owner (fr : Frame (FreshKeepW i) m n) :
    SlotModel.Schedule.owner n = SlotModel.Schedule.owner m := by
  apply fr.load (n := 32)
  refine ⟨SlotModel.fpuOwner.1,SlotModel.fpuOwner.2.1,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at lo hi
  have := i.isLt
  refine ⟨keep_low (SlotModel.fpuOwner.2.2 p lo hi).input ?_ (by omega),?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · unfold CallerPrivate Window
    omega

theorem FreshKeepW.mode (fr : Frame (FreshKeepW i) m n) (u : Fin 16) :
    memLoad n (SlotModel.Schedule.modeAddr u) 32 = memLoad m (SlotModel.Schedule.modeAddr u) 32 := by
  apply fr.load
  have rd := SlotModel.Schedule.mode_inside u
  refine ⟨rd.1,rd.2.1,?_⟩
  intro p lo hi
  have := i.isLt
  have := u.isLt
  have inp := (rd.2.2 p lo hi).input
  rw [SlotModel.Schedule.mode_nat] at lo hi
  refine ⟨keep_low inp ?_ (by omega),?_⟩
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases same : u.val = i.val <;> omega
  · unfold CallerPrivate Window
    by_cases lt : i.val ≤ u.val <;> omega

theorem FreshKeepW.peers {a d : PlatformState}
    (fr : Frame (FreshKeepW i) a.cpu.external d.cpu.external)
    (old : Assembly.Slice.PeerState i a) : Assembly.Slice.PeerState i d := by
  refine old.transfer ((FreshKeepW.owner fr).trans old.owned) ((FreshKeepW.mode fr i).trans old.mode)
    ⟨(FreshKeepW.control fr i 728 (.inl rfl)).trans old.active.root,?_,
      old.active.fx.frame (FreshKeepW.fx fr i)⟩ ?_
  · rw [FreshKeepW.control fr i 736 (.inr rfl)]
    exact old.active.fsLow
  · intro v ne
    exact ⟨FreshKeepW.held fr ne,FreshKeepW.fx fr v,fun off word => FreshKeepW.control fr v off word⟩

theorem resource_keepW (hp : Assembly.Slice.ResourceBytes p) : FreshKeepW i p := by
  refine ⟨resource_keep hp,?_⟩
  have := i.isLt
  unfold CallerPrivate Window
  unfold Assembly.Slice.ResourceBytes Direct.UserAlloc.brkArea Window at hp
  rcases hp with g | ⟨v,h⟩
  · omega
  · have := v.isLt
    by_cases lt : i.val ≤ v.val <;> omega

end Kernel.Proofs.Direct.RunGuardCold.Fresh
