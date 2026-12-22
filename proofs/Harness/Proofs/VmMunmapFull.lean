import Harness.Proofs.VmMunmapLarge
import Harness.Proofs.HugeRemove

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}
open VmClock

theorem sys_munmap_huge (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r k root 0x201340) (ptr : R r k 4 = sp) (room : Room sp 64)
    (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (ok : hugeRange slot (R r k 6) (R r k 2)) (nz : R r k 2 ≠ 0)
    (data : HugeUnmapData r k slot (hugeIndex (R r k 6)) (hugeCount (R r k 2))) :
    let i := hugeIndex (R r k 6)
    let n := hugeCount (R r k 2)
    ∃ l, Returned r k l (afterRoot (M r k) slot root) ret sp 0 (hugeUnmapMask slot i n sp) ∧
      HugeUnmapResult r k l slot i n ∧ R r l 5 = R r k 5 := by
  dsimp only
  obtain ⟨late,bad⟩ := munLargeLate ok nz
  rcases munEntry o h ptr (room.weaken (by decide)) top low late with ⟨valid,_⟩|⟨_,l,a⟩
  · exact False.elim (bad valid)
  rcases munFallback o a room low di data.row with ⟨_,b⟩|⟨reject,_⟩
  case inr => exact False.elim (reject ok)
  obtain ⟨c,callTop,ws,pos,arg,va,len⟩ := munLargeCall o b room di ok nz
  have hi := room.hi
  have next := hugeStackRange c.trail (by omega) data
  obtain ⟨m,run,stk,_,_,res,_⟩ := user_unmap_huge_range o hw base c.atEnd pos
    ((room.more 48 (by decide)).weaken (by decide)) callTop (by decide) arg va len next
  exact ⟨_,munLargeReturn o room low c.trail ws data run stk res⟩

theorem sys_munmap (o : Ordinary r) (hw : ReloadReady r) (base : IsRoot root)
    (h : Here r k root 0x201340) (ptr : R r k 4 = sp) (room : Room sp 64)
    (top : Contains (M r k) sp ret) (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (row : HugeData slot (M r k))
    (data : unmapValid (R r k 6) (R r k 2) →
      UnmapData r k slot (unmapIndex (R r k 6)) (unmapPages (R r k 2)))
    (huge : hugeRange slot (R r k 6) (R r k 2) → R r k 2 ≠ 0 →
      HugeUnmapData r k slot (hugeIndex (R r k 6)) (hugeCount (R r k 2))) :
    let i := unmapIndex (R r k 6)
    let n := unmapPages (R r k 2)
    let j := hugeIndex (R r k 6)
    let m := hugeCount (R r k 2)
    ∃ l, if unmapValid (R r k 6) (R r k 2) then
      Returned r k l (afterRoot (M r k) slot root) ret sp 0 (unmapMask slot i n sp) ∧
        UnmapResult r k l slot i n ∧ R r l 5 = R r k 5
      else if hugeRange slot (R r k 6) (R r k 2) ∧ R r k 2 ≠ 0 then
        Returned r k l (afterRoot (M r k) slot root) ret sp 0 (hugeUnmapMask slot j m sp) ∧
          HugeUnmapResult r k l slot j m ∧ R r l 5 = R r k 5
      else Returned r k l root ret sp invalid (localStack sp) := by
  dsimp only
  by_cases ok : unmapValid (R r k 6) (R r k 2)
  · obtain ⟨l,res⟩ := sys_munmap_valid o hw base h ptr room top low di ok (data ok)
    exact ⟨l,by rw [ite_eq_left ok]; exact res⟩
  by_cases large : hugeRange slot (R r k 6) (R r k 2) ∧ R r k 2 ≠ 0
  · obtain ⟨l,res⟩ := sys_munmap_huge o hw base h ptr room top low di large.1 large.2
      (huge large.1 large.2)
    exact ⟨l,by rw [ite_eq_right ok,ite_eq_left large]; exact res⟩
  · obtain ⟨l,res⟩ := sys_munmap_invalid o h ptr room top low di row ok large
    exact ⟨l,by rw [ite_eq_right ok,ite_eq_right large]; exact res⟩

end JobChannel.HTTPS.Agent.Low
