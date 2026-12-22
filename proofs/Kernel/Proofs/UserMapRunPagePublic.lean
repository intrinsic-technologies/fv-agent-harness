import Kernel.Proofs.UserMapRunPageTrack
import Kernel.Proofs.HighCertRanges

namespace Kernel.Proofs.Direct.HighCert.PublicTrack
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Proofs.Direct.UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {s : Fin 16} {va sp ret : Addr} {x y : View}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem zero_map_frame (hw : valid w) (h : MapCaller s va sp ret x) (c : PageCall s va sp x y)
    (log : ∀ j, j < 4096 → J (frameBase s va + bump j) 0) :
    PublicTrack w D J 2061 y (PageZero s va sp x) := by
  have stack : Inside Workspace (bottom sp) 16 := by
    simpa using h.area.sub 0 16 (by decide)
  have back : UserRun.SlotBacked y.ram s := c.mem.symm ▸ h.saved_back
  have call := HighCopy.small_call c.pc c.rsp stack back h.small.dir_lt (idx va) c.arg
  refine (PublicTrack.ofDirect call).bind (k := 2060) fun _ enter => ?_
  have off := (safeSmall hw s h.small.dir_lt (idx va)).offKey
  exact (PublicTrack.kzero_page enter.entry off log).weaken fun _ z =>
    c.zeroed h (enter.finish c.rsp z)

theorem map_page (hw : valid w) (h : MapCaller s va sp ret x)
    (log : memLoad x.ram (pte s va) 64 = 0 → ∀ j, j < 4096 → J (frameBase s va + bump j) 0) :
    PublicTrack w D J (mapCost x.ram s va) x (MapPost s va sp ret x) := by
  unfold mapCost
  refine (PublicTrack.ofDirect (page_to_branch h)).bind fun _ a => ?_
  split
  · rename_i hole
    refine (PublicTrack.ofDirect (prepare_zero h a hole)).bind (k := 2071) fun _ c => ?_
    exact (zero_map_frame hw h c (log hole)).bind (k := 10) fun _ z =>
      PublicTrack.ofDirect (after_zero h z hole)
  · exact PublicTrack.ofDirect (map_existing h a ‹_›)

end Kernel.Proofs.Direct.HighCert.PublicTrack

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule HighCert.PublicTrack.zero_map_frame
slot_rule HighCert.PublicTrack.map_page

end Kernel.Proofs.Direct.SlotModel
