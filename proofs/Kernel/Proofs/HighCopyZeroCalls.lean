import Kernel.Proofs.HighCopyRanges
import Kernel.Proofs.FsRunPool

namespace Kernel.Proofs.Direct.HighCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem ip205480 : Site 0x205480 (Form.call 0x1abb) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207a2b : Site 0x207a2b (Form.call 0xfffff510) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip2036e9 : Site 0x2036e9 (Form.call 0x3852) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

def offCall (s d : Addr) (n : Nat) (p : Addr) :=
  ¬ Window d.toNat n p ∧ ¬ Window s.toNat 16 p

structure ZeroCalled (s ret dst d : Addr) (x y : View) : Prop where
  entry : ZeroCaller s ret dst d y
  regs : KeepsRegs [4] x.regs y.regs
  flags : y.flags = x.flags
  ram : y.ram = memStore x.ram (s+8) ret

structure Zeroed (s ret dst d : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = x.regs[4]
  ptr : y.regs[0] = dst
  index : y.regs[1] = 512
  regs : KeepsRegs [0,1] x.regs y.regs
  flags : y.flags = (cmpSpec 512#64 512#64).store x.flags
  cleared : Bytes y.ram d.toNat 4096 (fun _ => 0)
  frame : Frame (offCall s d 4096) x.ram y.ram
  keep : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome

variable {s pc ret dst d : Addr} {x y z : View} {u : Fin 16} {n : Nat}

theorem call_frame (stack : Inside Workspace s 16) (ram : y.ram = memStore x.ram (s+8) ret)
    (hf : Frame (outside s d n) y.ram z.ram) : Frame (offCall s d n) x.ram z.ram := by
  have h := stack.1
  have add : (s+8).toNat = s.toNat + 8 := addr_sum s 8 (by omega)
  refine Frame.trans ?_ (hf.mono ?_)
  · rw [ram]
    exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
      fun _ hp lo hi => hp.2 (by unfold Window; omega)
  · intro p hp
    refine ⟨hp.1,?_⟩
    have := hp.2
    unfold Window at *
    omega

theorem zero_call {delta : BitVec 32} (site : Site pc (Form.call delta))
    (jump : pc+5+delta.signExtend 64 = 0x206f40) (next : pc+5 = ret)
    (low : ret.toNat < 2^30) (ip : x.pc = pc) (sp : x.regs[4] = s+16)
    (stack : Inside Workspace s 16) (arg : x.regs[7] = d)
    (high : BusMemory.High dst d 4096)
    (present : ∀ i, i < 4096 → (peek x.ram (d + bump i)).isSome) :
    Cert 1 x (ZeroCalled s ret dst d x) := by
  have off : x.sp - 8 = s+8 := by
    change x.regs[4] - 8 = _
    rw [sp,show s+16 = s+8+8 by rw [BitVec.add_assoc]; rfl, BitVec.add_sub_cancel]
  refine Cert.call site 0x206f40 ret jump next (by decide) ip ?_ ?_
  · rw [off]; exact stack.sub 8 8 (by decide)
  rw [off]
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,high,?_,stack,low,word64_at _ _ _⟩,?_,rfl,rfl⟩
  · simp [View.put]
  · simp [View.put,arg]
  · exact fun i hi => memStore_isSome _ _ _ _ (present i hi)
  · intro j hj keep
    simp at keep
    simp [View.put,Ne.symm keep]

theorem ZeroCalled.finish (c : ZeroCalled s ret dst d x y) (sp : x.regs[4] = s+16)
    (post : ZeroPost s ret dst d y z) : Zeroed s ret dst d x z := by
  refine ⟨post.pc,post.sp.trans sp.symm,post.ptr,post.index,?_,?_,post.cleared,
    call_frame c.entry.stack c.ram post.frame,?_⟩
  · intro j hj keep
    by_cases eq : j = 4
    · subst j
      exact post.sp.trans sp.symm
    simp at keep
    exact (post.regs j hj (by simp [keep.1,keep.2,eq])).trans (c.regs j hj (by simp [eq]))
  · rw [post.flags,c.flags]
  · intro p hp
    apply post.keep
    rw [c.ram]
    exact memStore_isSome _ _ _ _ hp

theorem small_call (ip : x.pc = 0x205480) (sp : x.regs[4] = s+16) (stack : Inside Workspace s 16)
    (back : UserRun.SlotBacked x.ram u) {k : Nat} (hk : k < 32) (l : Fin 512)
    (arg : x.regs[7] = SlotMap.base4K u k l) :
    let p := SlotMap.base4K u k l
    Cert 1 x (ZeroCalled s 0x205485 (kva p) p x) := by
  obtain ⟨_,⟨_,lo,hi⟩,_⟩ := SlotMap.base4K_geometry u hk l
  exact zero_call ip205480 (by decide +kernel) rfl (by decide) ip sp stack arg
    (slot u lo hi) (small_region (P := HighCert.Writable) back hk l).present

theorem huge_call (ip : x.pc = 0x207a2b) (sp : x.regs[4] = s+16) (stack : Inside Workspace s 16)
    (back : UserRun.SlotBacked x.ram u) {j : Nat} {k : Fin 512}
    (fit : SlotMap.offset2M j k + hugePageSize ≤ hugeBytes u) {i : Nat} (hi : i < 512)
    (arg : x.regs[7] = SlotMap.base2M u j k + bump (4096*i)) :
    let p := SlotMap.base2M u j k + bump (4096*i)
    Cert 1 x (ZeroCalled s 0x207a30 (kva p) p x) := by
  have region := huge_region (P := HighCert.Writable) back fit hi
  refine zero_call ip207a2b (by decide +kernel) rfl (by decide) ip sp stack arg ?_ region.present
  rcases region.mapping with high | ⟨eq,low⟩
  · exact high
  · have := low.1
    unfold kva at eq
    have bad := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add] at bad
    simp only [BitVec.reduceToNat] at bad
    omega

end Kernel.Proofs.Direct.HighCopy
