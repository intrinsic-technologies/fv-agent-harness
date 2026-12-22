import Kernel.Proofs.UserAllocRunDispatch
import Kernel.Proofs.UserAllocRunMunmapRange

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF_nat)
open Kernel.Proofs.Direct.UserAlloc (BrkBounds brkArea)
open Kernel.Proofs.Direct.UserMap (cr3Addr cr3_nat current layoutArea)
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall GuardBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {s : Fin 16} {nr : Nat} {x y : View}

theorem Started.guards (h : Started s nr x y) : Frame GuardBytes x.ram y.ram :=
  h.frame.mono fun _ hp => hp.outside s

theorem Started.current (h : Started s nr x y) :
    current y.ram s = current x.ram s := by
  unfold Direct.UserMap.current
  refine congrArg (fun a => a == (bump s.val).setWidth 32) (h.guards.load ?_)
  refine ⟨by decide,by decide,fun p lo hi => .inl ?_⟩
  exact ⟨lo,hi⟩

theorem Started.arena (h : Started s nr x y) (a : Arena s x.ram) : Arena s y.ram := by
  constructor
  · apply a.layout.frame
    apply h.frame.mono
    intro p hp
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    unfold layoutArea Window at hp
    omega
  · intro same
    rw [h.current] at same
    refine (h.frame.load ?_).trans (a.root same)
    have addr := cr3_nat s
    refine ⟨by omega,by omega,?_⟩
    intro p lo hi
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega

theorem Started.protected (h : Started s nr x y) : Frame UserState.Protected x.ram y.ram := by
  apply h.frame.mono
  intro p hp
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  unfold UserState.Protected BootPT.area Descriptors.Area at hp
  omega

theorem Started.brkFrame (h : Started s nr x y) : Frame (brkArea s) x.ram y.ram := by
  apply h.frame.mono
  intro p hp
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  unfold brkArea Window at hp
  omega

theorem Started.brk (h : Started s nr x y) (b : BrkBounds x.ram s) : BrkBounds y.ram s :=
  b.frame h.brkFrame

end Kernel.Proofs.Direct.SlotModel.UserAlloc
