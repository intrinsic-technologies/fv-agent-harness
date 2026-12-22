import Kernel.Proofs.RandomRunBlockSites
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

def outsideLocals (p : Addr) := ¬ Window 0x123fdc0 168 p

structure BlockState (x : View) (pc : Addr) (y : View) : Prop where
  ip : y.pc = pc
  sp : y.regs[4] = 0x123fdc0
  bp : y.regs[5] = 0x123fe90
  ptr : memLoad y.ram 0x123fe00 64 = 0x123fea0
  frame : Frame outsideLocals x.ram y.ram

structure BlockKey (x : View) (i : Nat) (y : View) : Prop where
  ip : y.pc = if i = 8 then 0x206917 else 0x206900
  index : y.regs[0] = bump (16 + 4*i)
  sp : y.regs[4] = 0x123fdc0
  bp : y.regs[5] = 0x123fe90
  ptr : y.regs[6] = 0x123fea0
  frame : Frame outsideLocals x.ram y.ram

structure BlockCopy (x : View) (i : Nat) (y : View) : Prop extends
    BlockState x (if i = 16 then 0x206954 else 0x206940) y where
  index : y.regs[0] = bump i

variable {x y : View} {i : Nat}

theorem localStore {m m' : Ram} {k : Nat} {a : Addr} {v : BitVec k}
    (h : Frame outsideLocals m m') (lo : 0x123fdc0 ≤ a.toNat)
    (hi : a.toNat + k/8 ≤ 0x123fe68) : Frame outsideLocals m (memStore m' a v) :=
  Frame.afterWrite _ _ _ h (by omega) fun _ hp l u => hp (by unfold Window; omega)

theorem blockConstants (pc : x.pc = 0x2068d4) (sp : x.regs[4] = 0x123fdc0)
    (bp : x.regs[5] = 0x123fe90) (ptr : x.regs[6] = 0x123fea0) :
    Cert 6 x (BlockKey x 0) := by
  apply Cert.atPc pc
  random_constants [bp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [bump]
  · simp [sp]
  · simp [bp]
  · simp [ptr]
  · simp only [bp]
    exact localStore (localStore (Frame.refl _) (by decide) (by decide)) (by decide) (by decide)

theorem atDisp (base disp : Addr) (idx : Nat) :
    base + bump idx + disp = (base + disp) + bump idx := by
  rw [BitVec.add_assoc,BitVec.add_comm (bump idx),← BitVec.add_assoc]

theorem blockKeyWord (hi : i < 8) (h : BlockKey x i y) :
    Cert 5 y (BlockKey x (i+1)) := by
  have pc : y.pc = 0x206900 := h.ip.trans (ite_eq_right (by omega))
  have src : Inside Inputs (bump (16+4*i) + 0x629930) 4 := by
    rw [BitVec.add_comm]
    direct_guard [bump]
  have addr : (0x123fe90 : Addr) + bump (16+4*i) + 0xffffffffffffff30#64 =
      0x123fdc0 + bump (16+4*i) := atDisp _ _ _
  have dst : Inside Workspace (0x123fdc0 + bump (16+4*i)) 4 := by direct_guard [bump]
  have num : (0x123fdc0 + bump (16+4*i)).toNat = 0x123fdc0 + (16+4*i) :=
    addr_sum 0x123fdc0 (16+4*i) (by simp; omega)
  have inc : (addSpec (bump (16+4*i)) 4#64).1 = bump (16+4*(i+1)) := by
    change bump (16+4*i) + bump 4 = _
    rw [bump_add,Nat.mul_succ,Nat.add_assoc]
  have back := bump_branch (limit := 48) (16+4*(i+1)) (by omega) (by decide)
    0x206900 0x206917
  simp only [show 16 + 4 * (i+1) = 48 ↔ i+1 = 8 by omega] at back
  apply Cert.atPc pc
  direct_step ip206900
  · rw [h.index]; exact src
  direct_step ip206906
  · rw [h.index,h.bp,addr]; exact dst
  direct_step ip20690d
  direct_step ip206911
  direct_jcc ip206915 to 0x206900 else 0x206917
  apply Cert.done
  rw [h.index,h.bp,addr,inc]
  refine ⟨back,?_,?_,?_,?_,localStore h.frame (by omega) (by omega)⟩
  · simp
  · simp [h.sp]
  · simp [h.bp]
  · simp [h.ptr]

theorem blockCounter (h : BlockKey x 8 y) : Cert 7 y (BlockCopy x 0) := by
  have pc : y.pc = 0x206917 := h.ip
  apply Cert.atPc pc
  random_block_counter [h.bp,h.ptr]
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,?_,?_⟩,?_⟩
  · simp [h.sp]
  · simp [h.bp]
  · direct_readback [h.bp,h.ptr]
  · simp only [h.bp]
    repeat' first
      | exact h.frame
      | refine localStore ?_ (by decide) (by decide)
  · simp [Form.xor_self,bump]

theorem shiftTwo (i : Nat) : bump i <<< 2 = bump (4*i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 i * BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_mul,Nat.mul_comm]; rfl

theorem blockCopyWord (hi : i < 16) (h : BlockCopy x i y) : Cert 5 y (BlockCopy x (i+1)) := by
  have pc : y.pc = 0x206940 := h.ip.trans (ite_eq_right (by omega))
  have load : (0x123fe90 : Addr) + bump (4*i) + 0xffffffffffffff30#64 =
      0x123fdc0 + bump (4*i) := atDisp _ _ _
  have store : (0x123fe90 : Addr) + bump (4*i) + 0xffffffffffffff80#64 =
      0x123fe10 + bump (4*i) := atDisp _ _ _
  have src : Inside Inputs (0x123fdc0 + bump (4*i)) 4 := by direct_guard [bump]
  have dst : Inside Workspace (0x123fe10 + bump (4*i)) 4 := by direct_guard [bump]
  have num : (0x123fe10 + bump (4*i)).toNat = 0x123fe10 + 4*i :=
    addr_sum 0x123fe10 (4*i) (by simp; omega)
  apply Cert.atPc pc
  direct_step ip206940
  · rw [h.index,h.bp,shiftTwo,load]; exact src
  direct_step ip206947
  · rw [h.index,h.bp,shiftTwo,store]; exact dst
  reg_step ip20694b with [h.index,bump_next]
  direct_step ip20694e
  direct_jcc ip206952 to 0x206940 else 0x206954
  apply Cert.done
  simp only [h.bp,shiftTwo,load,store]
  refine ⟨⟨?_,?_,?_,?_,localStore h.frame (by omega) (by omega)⟩,?_⟩
  · exact bump_branch (limit := 16) (i+1) hi (by decide) 0x206940 0x206954
  · simp [h.sp]
  · simp [h.bp]
  · rw [read_past _ _ _ _ _ ?_,h.ptr]
    unfold Separate
    simp only [num,show (0x123fe00 : Addr).toNat = 0x123fe00 by rfl]
    omega
  · simp

theorem blockInit (pc : x.pc = 0x2068d4) (sp : x.regs[4] = 0x123fdc0)
    (bp : x.regs[5] = 0x123fe90) (ptr : x.regs[6] = 0x123fea0) :
    Cert 133 x (BlockState x 0x206954) := by
  refine (blockConstants pc sp bp ptr).bind (m := 127) fun _ h => ?_
  refine (Cert.iterate (cost := 5) (limit := 8) (BlockKey x)
    (fun hi k => blockKeyWord hi k) 8 rfl h).bind (m := 87) fun _ j => ?_
  refine (blockCounter j).bind (m := 80) fun _ k => ?_
  exact (Cert.iterate (cost := 5) (limit := 16) (BlockCopy x)
    (fun hi c => blockCopyWord hi c) 16 rfl k).weaken fun _ c => c.toBlockState

end Kernel.Proofs.Direct.RandomRun
