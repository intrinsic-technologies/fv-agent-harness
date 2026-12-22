import Kernel.Proofs.FamilyVmMapLoggedStores
import Kernel.Proofs.HighCopySlotLoop
import Kernel.Proofs.HighCopySlotSites
import Kernel.Proofs.HighCopySlot

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.HighCopy
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

theorem callZero {delta : BitVec 32} {pc s ret dst d : Addr} {x : View}
    (site : PC.Site Mx.Fixed pc (SlotModel.Form.call delta))
    (jump : pc+5+delta.signExtend 64 = 0x206f40) (next : pc+5 = ret)
    (low : ret.toNat < 2^30) (ip : x.pc = pc) (sp : x.regs[4] = s+16)
    (stack : Inside SlotModel.Workspace s 16) (stackD : Inside Workspace s 16)
    (lo : 0x1220000 ≤ (s+8#64).toNat) (arg : x.regs[7] = d)
    (high : BusMemory.High dst d 4096)
    (present : ∀ i, i < 4096 → (peek x.ram (d + bump i)).isSome) :
    Cert 1 x (ZeroCalled s ret dst d x) := by
  have off : x.sp - 8 = s+8 := by
    change x.regs[4] - 8 = _
    rw [sp,show s+16 = s+8+8 by rw [BitVec.add_assoc]; rfl, BitVec.add_sub_cancel]
  refine AvoidCert.call site 0x206f40 ret jump next (by decide) ip ?_ ?_ ?_
  · rw [off]
    exact stack.sub 8 8 (by decide)
  · rw [off]
    exact stackAvoid lo (stack.sub 8 8 (by decide)).1
  rw [off]
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,high,?_,stackD,low,word64_at _ _ _⟩,?_,rfl,rfl⟩
  · simp [View.put]
  · simp [View.put,arg]
  · exact fun i hi => memStore_isSome _ _ _ _ (present i hi)
  · intro j hj keep
    simp at keep
    simp [View.put,Ne.symm keep]

theorem smallCallZero {s : Addr} {x : View} {u : Fin 16} (ip : x.pc = 0x205480)
    (sp : x.regs[4] = s+16) (stack : Inside SlotModel.Workspace s 16)
    (stackD : Inside Workspace s 16) (lo : 0x1220000 ≤ (s+8#64).toNat)
    (back : UserRun.SlotBacked x.ram u) {k : Nat} (hk : k < 32) (l : Fin 512)
    (arg : x.regs[7] = SlotMap.base4K u k l) :
    let p := SlotMap.base4K u k l
    Cert 1 x (ZeroCalled s 0x205485 (kva p) p x) := by
  obtain ⟨_,⟨_,lo',hi'⟩,_⟩ := SlotMap.base4K_geometry u hk l
  exact callZero (mark _ _ SlotModel.HighCopy.ip205480 rfl unchanged) (by decide +kernel) rfl
    (by decide) ip sp stack stackD lo arg (slot u lo' hi')
    (small_region (P := HighCert.Writable) back hk l).present

theorem entryZero {p dst : Addr} {x : View} (pc : x.pc = 0x206f40) (arg : x.regs[7] = p)
    (h : BusMemory.High dst p 4096) (stack : Inside SlotModel.Workspace (x.regs[4]-8) 8)
    (lo : 0x1220000 ≤ (x.regs[4]-8).toNat) :
    Cert 10 x (ZeroPage.Entered x dst) := by
  have choose : (p >>> 32 == 0) = false := beq_eq_false_iff_ne.mpr (high_bits h.lo)
  have addr : 0xffff800000000000#64 + p = dst := kvaddr h
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ SlotModel.ZeroPage.ip206f40 rfl unchanged) with [arg,choose,addr]
  all_goals first
    | exact stack
    | exact stackAvoid lo stack.1
    | skip
  slot_avoid_step (mark _ _ SlotModel.ZeroPage.ip206f41 rfl unchanged) with [arg,choose,addr]
  slot_avoid_step (mark _ _ SlotModel.ZeroPage.ip206f44 rfl unchanged) with [arg,choose,addr]
  slot_avoid_step (mark _ _ SlotModel.ZeroPage.ip206f47 rfl unchanged) with [arg,choose,addr]
  slot_avoid_step (mark _ _ SlotModel.ZeroPage.ip206f4b rfl unchanged) with [arg,choose,addr]
  slot_avoid_step (mark _ _ SlotModel.ZeroPage.ip206f55 rfl unchanged) with [arg,choose,addr]
  slot_avoid_step (mark _ _ SlotModel.ZeroPage.ip206f58 rfl unchanged) with [arg,choose,addr]
  slot_avoid_step (mark _ _ SlotModel.ZeroPage.ip206f5b rfl unchanged) with [arg,choose,addr]
  slot_avoid_step (mark _ _ SlotModel.ZeroPage.ip206f5f rfl unchanged) with [arg,choose,addr]
  slot_avoid_step (mark _ _ SlotModel.ZeroPage.ip206f61 rfl unchanged) with
    [arg,choose,addr,Direct.Form.nop]
  all_goals first
    | exact trivial
    | (simp only [Direct.Form.nop]; done)
    | (simp [Direct.Form.nop,nopMemLen]; done)
    | skip
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · have form (af : Bool) : condHolds 4#4 (testSpec af (p >>> 32) (p >>> 32)) = false :=
      (Form.test_equal _ _).trans choose
    simp [form]
  · simp
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,c,d⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]
  · exact ⟨_,rfl⟩

end Kernel.Proofs.Registry.PC.Journal
