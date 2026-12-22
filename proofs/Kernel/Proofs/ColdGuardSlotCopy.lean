import Kernel.Proofs.ColdGuardSlotCell
import Kernel.Proofs.SlotCopy

namespace Kernel.Proofs.Direct.ColdGuard.SlotInit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.SlotInit hiding copy
open NicExec (GuardCert)
open SlotMap (table cell link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {s : Fin 16} {x y : View}

local macro "copy_word " site:term:max slot:term:max page:num i:num " at " dst:term:max
    " using " reg:term:max : tactic => `(tactic|
  (have addr : cell $slot $page $i = $dst := by first | exact cell_0 _ _ | rfl
   refine writeCell $site $slot $page (by decide) $i rfl ?_ ?_
   · rw [addr]
     direct_wide
     rw [$reg:term]
   rw [addr]
   direct_wide))

local macro "copy_load " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine GuardCert.issue $site rfl ?_ (fun _ => .nil) (fun _ => ?_)
   all_goals try direct_wide
   all_goals try simp (disch := first | decide +kernel | omega) [$[$facts:term],*,early]
   · direct_guard [$facts,*]))

theorem copy (h : Located s x y) (src : Source x.ram) (blank : cleared s 67 x.ram) :
    GuardCert 15 y (Leaf s x 0) := by
  have b0 := bounds s 0 (by decide)
  have b1 := bounds s 1 (by decide)
  have hi : memLoad x.ram 0x1a00800#64 64 = 0x1a02023#64 := src.hi.read
  have dir : memLoad x.ram 0x1a01000#64 64 = 0x1a04023#64 := src.dir.read
  have nic : memLoad x.ram 0x1a01010#64 64 = 0x1a06023#64 := src.nic.read
  have uart : memLoad x.ram 0x1a01018#64 64 = 0x1a07023#64 := src.uart.read
  have a : (table s 0 + 2048#64).toNat = (table s 0).toNat + 2048 :=
    addr_sum _ 2048 (by omega)
  have b : (table s 1 + 16#64).toNat = (table s 1).toNat + 16 :=
    addr_sum _ 16 (by omega)
  have d : (table s 1 + 24#64).toNat = (table s 1).toNat + 24 :=
    addr_sum _ 24 (by omega)
  apply GuardCert.atPc h.pc
  guard_step ip205183 with [h.r8]
  copy_word ip205187 s 0 0 at (table s 0) using h.r2
  copy_load ip20518a with [h.r11,h.ram,hi]
  copy_word ip205191 s 0 256 at (table s 0 + 2048#64) using h.r2
  copy_load ip205198 with [h.r7,h.ram,dir]
  copy_word ip20519b s 1 0 at (table s 1) using h.r0
  copy_load ip20519e with [h.r7,h.ram,nic]
  copy_word ip2051a2 s 1 2 at (table s 1 + 16#64) using h.r0
  copy_load ip2051a6 with [h.r7,h.ram,uart]
  copy_word ip2051aa s 1 3 at (table s 1 + 24#64) using h.r0
  guard_step ip2051ae with [h.r6]
  copy_word ip2051b2 s 1 4 at (table s 1 + 32#64) using h.r0
  guard_step ip2051b6 with [h.r3]
  guard_step ip2051bd with []
  guard_step ip2051bf with []
  apply GuardCert.done
  refine ⟨⟨?_,h.keep.trans ?_,?_,?_⟩,rfl,?_,?_,?_,?_,?_⟩
  · simp [h.r4]
  · slot_keeps
  · obtain ⟨_,he⟩ := h.flags
    simp only [he,Form.overwrite]
    exact ⟨_,rfl⟩
  · exact setup_written blank
  · simp [h.r0]
  · simp [h.r1]
  · simp [table]
  · simp [h.r3]
  · simp [bump]

end Kernel.Proofs.Direct.ColdGuard.SlotInit
