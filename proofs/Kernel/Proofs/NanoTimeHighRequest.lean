import Kernel.Proofs.NanoTimeRequest
import Kernel.Proofs.NanoTimeSlotEntry
import Kernel.Proofs.NanoTimeSlotFrame

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {s ret tick : Addr} {u : Fin 16} {x y z : View}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b₀ b : PlatformState} {J : Addr → UInt8 → Prop}

theorem toStamp (call : SysTransition.Caller u ret x) (nr : SysTransition.number x = 32)
    (stack : Direct.NanoTime.Sys.Stack s) (sp : x.regs[4] = s+64)
    (valid : (selector x).toNat ≤ 1) :
    Cert 34 x (fun t => ∃ y, Selected u s ret x y ∧ Direct.NanoTime.Sys.Entered s y t ∧
      ∀ v, Frame (c6iMetalLayout.slotRange v).contains x.ram y.ram) := by
  apply (dispatch call nr).bind (m := 13)
  intro y h
  have sel := selected call stack sp h (.refl _)
  have ok : y.regs[6].toNat ≤ 1 := by rw [sel.id]; exact valid
  apply (enter stack sel.pc sel.sp ok).weaken
  intro t post
  refine ⟨y,sel,post,?_⟩
  intro v
  rw [h.mem]
  apply (pushed_frame call).mono
  intro p hp
  have high := call.hi
  have low := Nat.le_trans (c6iMetalLayout_slotBounds v).1 hp.1
  unfold Window
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem imageOfFrame (hc : Ready w e b) {m : Ram} (image : UserState.Image m)
    (fr : Frame BootPT.area m b.cpu.external) : UserState.Image b.cpu.external :=
  ⟨image.boot.frame fr,image.devices.frame fr,
    fun v => (image.slots v).frame (fr.mono (UserState.pages_area v)),hc.tables.installed⟩

theorem makeRequest (hc : Ready w e b) (stack : Direct.NanoTime.Sys.Stack s)
    (sp : x.regs[4] = s+64) (layout : UserMap.LayoutWords x.ram)
    (image : UserState.Image x.ram) (backed : UserRun.SlotBacked x.ram u)
    (sel : Selected u s ret x y) (slots : ∀ v, Frame (c6iMetalLayout.slotRange v).contains x.ram y.ram)
    (post : Direct.NanoTime.Sys.AtCopy s y tick z) (same : Matches z (view b))
    (fr : Frame (Resume.StableByte w) z.ram b.cpu.external) :
    Request u s ret x tick (view b) := by
  have src := post.actual stack sel.word same
  have frame := sel.frame.trans src.frame
  have eq (v : Fin 16) : Frame (c6iMetalLayout.slotRange v).contains x.ram b.cpu.external := by
    refine (slots v).trans (((post.frame stack).mono ?_).trans (fr.mono ?_))
    · intro p hp
      have hi := stack.hi
      have low := Nat.le_trans (c6iMetalLayout_slotBounds v).1 hp.1
      unfold Window
      omega
    · exact fun p hp => (slot_outside hc.world v p hp).1
  refine ⟨stack,sp,⟨y,sel,src⟩,src.layout stack (sel.layout stack layout),?_,
    backed.frame (eq u),frame,eq⟩
  apply imageOfFrame hc image
  apply frame.mono
  intro p hp
  have hi := stack.hi
  refine ⟨Direct.Inputs.tables hp,?_⟩
  unfold BootPT.area at hp
  unfold Window
  omega

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
