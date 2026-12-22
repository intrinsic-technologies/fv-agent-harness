import Kernel.Proofs.UserAllocRunEpilogue
import Kernel.Proofs.SysTransitionSchedule

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule (stackTF)
open Kernel.Proofs.Direct.SlotModel.Schedule (stride)
open Kernel.Proofs.Direct.UserAlloc (kept BrkBounds brkArea)
open Kernel.Proofs.Direct.ProcessRun (role_inside RoleBytes)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Reply AtSchedule raxCell stateCell rax_nat state_field)
open Unmap (Returned safe)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure DispatchFrame (s : Fin 16) (x : View) : Prop where
  bx : x.regs[3] = stackTF
  index : x.regs[15] = stride s
  outer : memLoad x.ram 0x123ff48 64 = 0x2070b2
  live : memLoad x.ram (stateCell s) 32 = 1

def offResult (s : Fin 16) (p : Addr) := ¬ Window (raxCell s).toNat 8 p

structure Posted (s : Fin 16) (x : View) (v : Addr) (y : View) : Prop extends AtSchedule y where
  value : WordAt y.ram (raxCell s) v
  frame : Frame (fun p => safe s p ∧ offResult s p) x.ram y.ram
  image : UserState.Image x.ram → UserState.Image y.ram
  brk : BrkBounds x.ram s → BrkBounds y.ram s

variable {s : Fin 16} {x y z : View} {v : Addr} {m n : Ram}

theorem DispatchFrame.reply (d : DispatchFrame s x) (r : Returned s x v y) : Reply s y :=
  ⟨r.pc,r.sp,r.bx.trans d.bx,r.r15.trans d.index⟩

theorem DispatchFrame.stack (d : DispatchFrame s x) (h : Frame (kept s) x.ram y.ram) :
    memLoad y.ram 0x123ff48 64 = 0x2070b2 := by
  refine (h.load ?_).trans d.outer
  refine ⟨by decide,by decide,fun p lo hi => kept.caller s ?_⟩
  simp only [BitVec.reduceToNat] at lo hi
  unfold Window
  omega

theorem DispatchFrame.state (d : DispatchFrame s x) (h : Frame (kept s) x.ram y.ram) :
    memLoad y.ram (stateCell s) 32 = 1 := by
  refine (h.load ?_).trans d.live
  rw [state_field]
  exact (role_inside s (off := 688) (by decide) (by decide)).mono fun _ => kept.role s

theorem storeResult (s : Fin 16) (m : Ram) (v : Addr) :
    Frame (offResult s) m (memStore m (raxCell s) v) := by
  have pos := rax_nat s
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega) fun _ h a b => h ⟨a,b⟩

theorem resultImage (h : Frame (offResult s) m n) (img : UserState.Image m) : UserState.Image n := by
  apply img.frame
  apply h.mono
  intro p hp
  have pos := rax_nat s
  unfold UserState.Protected BootPT.area Descriptors.Area at hp
  unfold offResult Window
  omega

theorem resultBrk (h : Frame (offResult s) m n) (b : BrkBounds m s) : BrkBounds n s := by
  apply b.frame
  apply h.mono
  intro p hp
  have pos := rax_nat s
  unfold brkArea Window at hp
  unfold offResult Window
  omega

end Kernel.Proofs.Direct.SlotModel.UserAlloc
