import Kernel.Proofs.UserMapRunVaPlan
import Kernel.Proofs.SlotModelSelected
import Kernel.Proofs.UserMapRunPageLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Selected
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserMap (MapCaller LivePage frameBase countAddr count_nat pte mapCost
  mapJournal offMap bottom offStack Lookup TranslateCaller VaCaller Translated translateCost LiveTranslation)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
variable {b c : PlatformState} {x y : View} {s i : Fin 16} {va sp ret : Addr}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {I : Resume.Post}

theorem after_map (sel : Selected w e i b) (h : MapCaller s va sp ret (view b))
    (ready : Ready w e c) (state : KernelState c) (kept : Kept b c) (data : DataKept b c)
    (post : LivePage w s va sp ret (view b) (view c)) : Selected w e i c := by
  have desc : Frame (DescriptorTables c6iMetalLayout).contains b.cpu.external c.cpu.external := by
    refine post.frame.mono fun p hp => ?_
    have area := UserFault.visible_protected (i := s) (.inr (.inr hp))
    have stable : Resume.StableByte w p := by
      refine ⟨?_,fun hit => area.off_nic sel.ready.world
        (nicAsyncDmaMemory_subset_nicMemory sel.ready.world.1.nicMmioBaseValid hit)⟩
      change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069 at hp
      rw [InterruptFrame.inside]
      omega
    have := h.bottom_nat
    have := h.room
    have := h.small.frame_lo s
    have := h.small.pte_lo s
    have := count_nat s
    change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069 at hp
    exact ⟨stable,by unfold offMap Window; omega⟩
  have mem := sel.memory
  exact ⟨ready,state,sel.system.transfer kept.regs,post.image sel.image,kept.root.trans sel.root,
    ⟨mem.holes.slot kept.tables,mem.installed.frame desc,
      fun p hp => post.keep _ (mem.trap p hp),ready.backed,
      fun t p hp => post.keep _ (mem.slots t p hp)⟩,
    by rw [data.debugctl]; exact sel.off⟩

end Kernel.Proofs.Direct.SlotModel.Selected
