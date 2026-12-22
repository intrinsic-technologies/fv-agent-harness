import Kernel.Proofs.UserFaultUnmapEntry
import Kernel.Proofs.ProcessRunFrame
import Kernel.Proofs.UserFaultUnmapBranch
import Kernel.Proofs.UserMapRunUnmapLive

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserMap (leaves countAddr count_nat outsideReset LiveUnmap)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {m n : Ram} {a p target ret arg : Addr} {i j : Fin 16} {x y : View}

def OffExit (i : Fin 16) (a p : Addr) : Prop :=
  Direct.Inputs p ∧ ¬ Window (a-16).toNat 16 p ∧ ¬ leaves i p ∧
    ¬ Window (countAddr i).toNat 8 p ∧ ¬ Window 0x20d1f8 4 p ∧ ¬ Window 0x20d1f0 4 p

theorem OffExit.stack (ha : ExitStack a) (hp : Window a.toNat (0x1240000 - a.toNat) p) :
    OffExit i a p := by
  have := ha.lo
  have := ha.hi
  have := ha.bottom
  have := count_nat i
  have := (SlotInit.bounds i 3 (by decide)).1
  unfold Window at hp
  refine ⟨Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),?_⟩
  unfold leaves Window
  omega

theorem OffExit.table (ha : ExitStack a) (hp : Window 0x20d210 (912*16) p)
    (other : ¬ Window (countAddr i).toNat 8 p) : OffExit i a p := by
  have := ha.lo
  have := ha.bottom
  have := (SlotInit.bounds i 3 (by decide)).1
  unfold Window at hp
  refine ⟨Workspace.input (.inl ⟨by omega,by omega⟩),?_,?_,other,?_,?_⟩
  all_goals
    try unfold leaves
    unfold Window
    omega

theorem OffExit.role (ha : ExitStack a) (hp : RoleBytes p) : OffExit i a p := by
  obtain ⟨u,hu⟩ := hp
  have := count_nat i
  apply OffExit.table ha <;> unfold Window at * <;> omega

theorem OffExit.peer (ha : ExitStack a) (other : j ≠ i) (hp : SlotInit.pages j p) :
    OffExit i a p := by
  have hb := UserState.pages_area j p hp
  have := ha.hi
  have := ha.bottom
  have := count_nat i
  refine ⟨by grind [Direct.Inputs],?_,Registry.leaf_other other hp,?_,?_,?_⟩
  all_goals
    unfold BootPT.area at hb
    unfold Window
    omega

theorem OffExit.layout (ha : ExitStack a) (hp : Window 0x20d010 0x190 p) : OffExit i a p := by
  have := ha.lo
  have := ha.bottom
  have := count_nat i
  have := (SlotInit.bounds i 3 (by decide)).1
  unfold Window at hp
  have data : inData p := by unfold inData; omega
  refine ⟨by grind [Direct.Inputs],?_⟩
  unfold leaves Window
  omega

theorem OffExit.paging (ha : ExitStack a) (fr : Frame (OffExit i a) m n)
    (old : Paging.LayoutWords m) : Paging.LayoutWords n := by
  have hf : Frame (Window 0x20d010 0x190) m n := fr.mono fun _ hp => OffExit.layout ha hp
  refine ⟨old.root.frame hf ?_,fun s => (old.slot s).frame hf ?_⟩
  · intro u hu
    unfold Window
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  · intro u hu
    have h := (Direct.UserMap.field_area s (a := 0x20d120) (by decide) (by decide)).byte u hu
    unfold Direct.UserMap.layoutArea Window at h
    unfold Window
    omega

theorem ExitCall.off (call : ExitCall x a target ret arg y) (ha : ExitStack a) (s : Fin 16) :
    Frame (OffExit s a) x.ram y.ram := by
  apply (call.frame ha).mono
  intro q h
  have := ha.lo
  have := ha.word
  have := ha.bottom
  have := h.2.1
  unfold Window at *
  omega

theorem off_unmap (h : LiveUnmap i (a-16) 0x200fc5 x y) : Frame (OffExit i a) x.ram y.ram := by
  apply h.frame.mono
  rintro q ⟨inp,stack,leaf,count,_⟩
  refine ⟨⟨?_,leaf,count⟩,inp⟩
  unfold Window at stack ⊢
  omega

theorem off_owner (m : Ram) (i : Fin 16) (a : Addr) : Frame (OffExit i a) m (dropOwner m i) := by
  unfold dropOwner
  split
  · exact Frame.afterWrite _ _ _ (.refl _) (by decide)
      fun _ hp lo hi => hp.2.2.2.2.1 ⟨lo,hi⟩
  · exact .refl _

theorem off_clear (m : Ram) (i : Fin 16) (a : Addr) :
    Frame (OffExit i a) m (memStore m 0x20d1f0 0xffffffff#32) :=
  Frame.afterWrite _ _ _ (.refl _) (by decide) fun _ hp lo hi => hp.2.2.2.2.2 ⟨lo,hi⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
