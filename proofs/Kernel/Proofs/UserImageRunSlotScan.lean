import Kernel.Proofs.UserImageRunSlotSites

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule UserImage.capacity
slot_rule UserImage.source_limit
slot_rule UserImage.locate
slot_rule UserImage.scan_skip
slot_rule UserImage.scan_enter
slot_rule UserImage.Scan.tail

namespace UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.UserImage (Scan scanPc flat flat_cell hugePages hugePages_bound low_byte)
variable {s d : Fin 16} {x y : View} {i : Nat} {m : Ram} {v : Addr}

variable {j : Nat}

theorem flat_valid (s : Fin 16) {p : Nat} (hp : p = 3 ∨ p = 35) (hj : j < 16384) :
    Inside Workspace (flat s p j) 8 := by
  rw [flat_cell]
  exact insideCell s (by omega) (by omega) _

theorem scan_test (l : Scan s x i y) (hi : i < hugePages s) (word : WordAt x.ram (flat s 35 i) v)
    (pc : Addr) (branch : ∀ af,
      (if condHolds 5#4 (testSpec af (v.extractLsb' 0 8) 1#8) then 0x20bd81#64 else 0x20bbfa#64) = pc) :
    Cert 2 y (fun z => z.pc = pc ∧ z.regs = y.regs ∧ z.ram = y.ram) := by
  have ip : y.pc = 0x20bbf0 := l.pc.trans (by simp [scanPc,Nat.ne_of_lt hi])
  have cell := flat_valid s (.inr rfl) (Nat.lt_of_lt_of_le hi (hugePages_bound s))
  have safe : Inside Inputs (flat s 35 i) 1 :=
    ⟨by have := cell.1; omega,cell.2.1,fun p lo up => Workspace.input (cell.2.2 p lo (by omega))⟩
  apply Cert.atPc ip
  slot_step ip20bbf0 with [FsRecovery.Form16.test8,l.ptr,l.index,scaled]
  · exact safe
  refine Cert.jcc32 ip20bbf4 0x20bd81 0x20bbfa (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  have read : memLoad y.ram (table s 35 + BitVec.ofNat 64 (8*i)) 8 = v.extractLsb' 0 8 := by
    rw [l.mem]
    exact low_byte word
  rw [read]
  exact branch _

end UserImage

slot_rule UserImage.scan_zero
slot_rule UserImage.scan_reject
slot_rule UserImage.scan_loop
slot_rule UserImage.preflight

namespace UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.UserImage (Saved Unwind LeavesReturned stored pop_sites)
variable {s d : Fin 16} {x y : View} {i : Nat} {m : Ram} {v : Addr}

theorem save (pc : x.pc = 0x20bb72) (sp : x.regs[4] = 0x123feb8#64) : Cert 8 x (Saved x) := by
  apply Cert.atPc pc
  slot_step ip20bb72 with [sp]
  · slot_guard [sp]
  slot_step ip20bb73 with [sp]
  slot_step ip20bb76 with [sp]
  · slot_guard [sp]
  slot_step ip20bb78 with [sp]
  · slot_guard [sp]
  slot_step ip20bb7a with [sp]
  · slot_guard [sp]
  slot_step ip20bb7c with [sp]
  · slot_guard [sp]
  slot_step ip20bb7e with [sp]
  · slot_guard [sp]
  slot_step ip20bb7f with [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp
  · simp
  · intro j hj free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]
  · rfl

theorem unwind (ret : memLoad x.ram 0x123feb8 64 = 0x2057c4)
    (h : Unwind m v y) (stack : Frame (Window 0x123fe88 56) (stored x) m) :
    Cert 7 y (fun z => LeavesReturned x v z ∧ z.ram = m) := by
  have safe : Inside Workspace 0x123fe88 56 := by slot_guard []
  have words : UserCopy.Words 0x123fe88 0x2057c4 x y.ram := by
    rw [h.mem]
    have before : UserCopy.Words 0x123fe88 0x2057c4 x (stored x) :=
      UserCopy.saved_words safe ret
    exact UserCopy.Words.frame before safe stack
  refine (UserCopy.restoreAt pop_sites h.pc h.sp safe (by decide) words).weaken fun z r => ?_
  exact ⟨⟨r.pc,r.sp,(r.regs 0 (by decide) (by decide)).trans h.ax,r.bx,r.bp,
    r.r12,r.r13,r.r14,r.r15⟩,r.mem.trans h.mem⟩

end UserImage

slot_rule UserImage.enter
slot_rule UserImage.scan
slot_rule UserImage.unwind_error
slot_rule UserImage.unwind_ok
slot_rule UserImage.success_return
slot_rule UserImage.error_return

end Kernel.Proofs.Direct.SlotModel
