import Kernel.Proofs.HighCopyZeroEntry
import Kernel.Proofs.HighCopyReturn

namespace Kernel.Proofs.Direct.HighCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

structure ZeroCaller (s ret dst d : Addr) (x : View) : Prop where
  pc : x.pc = 0x206f40
  sp : x.regs[4] = s+8
  arg : x.regs[7] = d
  high : BusMemory.High dst d 4096
  present : ∀ i, i < 4096 → (peek x.ram (d + bump i)).isSome
  stack : Inside Workspace s 16
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+8) 64 = ret

structure ZeroPost (s ret dst d : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+16
  ptr : y.regs[0] = dst
  index : y.regs[1] = 512
  regs : KeepsRegs [0,1,4] x.regs y.regs
  flags : y.flags = (cmpSpec 512#64 512#64).store x.flags
  cleared : Bytes y.ram d.toNat 4096 (fun _ => 0)
  frame : Frame (outside s d 4096) x.ram y.ram
  keep : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome

structure ZeroLoop (x : View) (s dst d : Addr) (i : Nat) (y : View) : Prop where
  pc : y.pc = ZeroPage.next i
  ptr : y.regs[0] = dst
  index : y.regs[1] = bump i
  sp : y.regs[4] = s
  regs : KeepsRegs [5,0,1,4] x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  exit : i = 512 → y.flags = (cmpSpec 512#64 512#64).store x.flags
  filled : ZeroPage.initialized d i y.ram
  frame : Frame (ZeroPage.away d) (memStore x.ram s x.regs[5]) y.ram
  keep : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome

variable {s ret dst d : Addr} {x y : View} {i : Nat}

theorem zero_start (h : ZeroCaller s ret dst d x) :
    Cert 10 x (ZeroLoop x s dst d 0) := by
  refine (zero_entry_high h.pc h.arg h.high (saved h.sp h.stack)).weaken fun y e => ?_
  have eq : x.regs[4]-8 = s := by rw [h.sp,BitVec.add_sub_cancel]
  have ram : y.ram = memStore x.ram s x.regs[5] := by rw [e.ram,eq]
  refine ⟨e.pc,e.ptr,e.index,e.stack.trans eq,?_,e.flags,fun f => by contradiction,
    fun _ hi => by omega,?_,?_⟩
  · exact e.regs.mono (by simp)
  · rw [ram]; exact Frame.refl _
  · rw [ram]; exact memStore_isSome _ _ _

theorem zero_log {p : Addr} {v : UInt8} (hi : i < 512)
    (mem : (p,v) ∈ (Write.store (ZeroPage.offset d i) 0#64).journal) :
    ∃ k < 4096, p = d + bump k ∧ v = 0 := by
  obtain ⟨j,hj,rfl,rfl⟩ := (BusMemory.entry_iff _ _ _ _).mp mem
  refine ⟨8*i+j,by omega,?_,?_⟩
  · change d + bump (8*i) + bump j = _
    rw [BitVec.add_assoc,bump_add]
  · simp [storedByte]

theorem zero_tail (h : ZeroCaller s ret dst d x) (hi : i < 512)
    (loop : ZeroLoop x s dst d i y) :
    Cert 3 ⟨0x206f78,y.regs,y.flags,memStore y.ram (ZeroPage.offset d i) 0#64⟩
      (ZeroLoop x s dst d (i+1)) := by
  reg_step ZeroPage.ip206f78 with [loop.index,bump_next]
  reg_step ZeroPage.ip206f7b with [loop.index,bump_next]
  direct_jcc ZeroPage.ip206f82 to 0x206f70 else 0x206f84
  apply Cert.done
  obtain ⟨f,fl⟩ := loop.flags
  have bound := h.high.hi
  have addr : (ZeroPage.offset d i).toNat = d.toNat + 8*i := addr_sum _ _ (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact bump_branch (limit := 512) (i+1) hi (by decide) 0x206f70 0x206f84
  · simp [loop.ptr]
  · simp
  · simp [loop.sp]
  · intro j hj ne
    have hj' : 1 ≠ j := fun eq => ne (by simp [eq])
    simp [hj']
    exact loop.regs j hj ne
  · rw [fl,Form.overwrite]
    exact ⟨_,rfl⟩
  · intro e
    rw [fl,Form.overwrite,e]
    rfl
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact WordAt.write _ _ _
    · have old : (ZeroPage.offset d j).toNat = d.toNat + 8*j := addr_sum _ _ (by omega)
      exact (loop.filled j lt).past (ZeroPage.offset d i) 0 (by unfold Separate; omega)
  · exact Frame.afterWrite _ (ZeroPage.offset d i) 0#64 loop.frame (by omega)
      fun _ out lo up => out (by unfold Window; omega)
  · exact fun p hp => memStore_isSome _ _ _ p (loop.keep p hp)

theorem zero_restore (h : ZeroCaller s ret dst d x) (loop : ZeroLoop x s dst d 512 y) :
    Cert 2 y (ZeroPost s ret dst d x) := by
  have sep : Separate s 16 d 4096 := by
    have := h.stack.1
    have := h.high.lo
    have := h.high.hi
    unfold Separate
    omega
  refine (restore ZeroPage.ip206f84 ZeroPage.ip206f85 loop.pc loop.sp h.stack
    h.target h.fetch (fun _ => sep) loop.frame).weaken fun z r => ?_
  refine ⟨r.pc,r.sp,(r.regs 0 (by decide) (by decide)).trans loop.ptr,
    (r.regs 1 (by decide) (by decide)).trans loop.index,r.kept loop.regs (by decide),
    r.flags.trans (loop.exit rfl),?_,?_,?_⟩
  · rw [r.ram]; exact cleared_bytes loop.filled
  · rw [r.ram]; exact framed h.stack loop.frame
  · rw [r.ram]; exact loop.keep

end Kernel.Proofs.Direct.HighCopy
