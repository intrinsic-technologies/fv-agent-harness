import Kernel.Proofs.UserMapRunUnmap
import Kernel.Proofs.UserMapRunSlotRegs

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule UserMap.ip205620
slot_rule UserMap.ip205621
slot_rule UserMap.ip205624
slot_rule UserMap.ip205629
slot_rule UserMap.ip20562c
slot_rule UserMap.ip20562f
slot_rule UserMap.ip205633
slot_rule UserMap.ip20563d
slot_rule UserMap.ip205641
slot_rule UserMap.ip205643
slot_rule UserMap.ip20564b
slot_rule UserMap.ip205652
slot_rule UserMap.ip205655
slot_rule UserMap.ip205659
slot_rule UserMap.ip205663
slot_rule UserMap.ip205666
slot_rule UserMap.ip205669
slot_rule UserMap.ip20566d
slot_rule UserMap.ip20566f
slot_rule UserMap.ip205670
slot_rule UserMap.ip205678
slot_rule UserMap.ip20567b
slot_rule UserMap.ip205682
slot_rule UserMap.ip205684
slot_rule UserMap.ip205695
slot_rule UserMap.ip205697
slot_rule UserMap.ip20569e
slot_rule UserMap.ip20569f
slot_rule UserMap.ip2056a4
slot_rule UserMap.ip2056a5

namespace UserMap
open Kernel.Proofs.Direct.UserMap (UnmapEntry countAddr count_nat)

theorem leaves_workspace (s : Fin 16) : Inside Workspace (SlotMap.table s 3) 0x40000 := by
  have := (SlotMap.table_geometry s (p := 3) (by decide)).1
  exact insideLeaf s (by omega) (by omega)

theorem UnmapEntry.stack {s : Fin 16} {bp : Addr} {x : View} (h : UnmapEntry s bp x) :
    Inside Workspace bp 16 := by
  have := h.lo
  have := h.hi
  exact ⟨by omega,by omega,fun p l u => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem count_workspace (s : Fin 16) : Inside Workspace (countAddr s) 8 := by
  have := count_nat s
  exact ⟨by omega,by omega,fun p l u => .inl ⟨by omega,by omega⟩⟩

end UserMap

slot_rule UserMap.cycle
slot_rule UserMap.clear
slot_rule UserMap.unmap_entry
slot_rule UserMap.unmap_to_count
slot_rule UserMap.reset
slot_rule UserMap.unmap_reset
slot_rule UserMap.choose_exit
slot_rule UserMap.unmap_to_exit
slot_rule UserMap.inactive
slot_rule UserMap.active
slot_rule UserMap.user_unmap_all

end Kernel.Proofs.Direct.SlotModel
