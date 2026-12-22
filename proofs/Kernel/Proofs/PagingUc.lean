import Kernel.Proofs.Loop
import Kernel.Proofs.UcWalkSlots

namespace Kernel.Proofs.Direct.Paging
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open BootPT

def install (m : Ram) :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore
    m 0x1a03000 0x80000000a800007b#64) 0x1a03008 0x80000000a800107b#64)
    0x1a08000 0x80000000ea60007b#64) 0x1a06a00 0x1a03023#64)
    0x1a07a98 0x1a08023#64) 0x1a01010 0x1a06023#64) 0x1a01018 0x1a07023#64

theorem installed (m : Ram) : UcWalk.Slots (install m) := by
  unfold install
  constructor
  all_goals
    repeat' first
      | (refine WordAt.past ?_ _ _ ?_; case refine_2 => decide)
      | exact WordAt.write _ _ _

theorem retain {m n : Ram} (h : Frame (fun a => ¬ ucUsed a) m n) {a : Addr}
    (w : UcWord a) (v : Addr) : Frame (fun p => ¬ucUsed p) m (memStore n a v) := by
  apply h.trans
  intro p hp
  apply memStore_getElem?_of_ne
  intro i hi eq
  subst p
  exact hp (w.byte i hi)

theorem install_frame (m : Ram) : Frame (fun a => ¬ucUsed a) m (install m) :=
  retain (retain (retain (retain (retain (retain (retain
    (Frame.refl m) .nic0 _) .nic1 _) .uart0 _) .nicDir _) .uartDir _) .nicPtr _) .uartPtr _

theorem install_ready {m : Ram} (h : Ready m) : Ready (install m) :=
  h.keep ((install_frame m).mono fun _ hp q => q.not_used hp)

end Kernel.Proofs.Direct.Paging
