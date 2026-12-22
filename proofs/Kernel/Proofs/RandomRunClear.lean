import Kernel.Proofs.RandomRunClearSites
import Kernel.Proofs.RandomRunOutput
import Kernel.Proofs.StoreSmall

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def storeDword (am : AddrMode) (v : BitVec 32) : Form where
  bytes := 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 v)
  book := record (6+am.tail.length) .store (fun _ => false)
  guard x := Inside Workspace (x.ea am (6+am.tail.length)) 4
  eval x _ :=
    let k := 6+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store (x.ea am k) v⟩

theorem storeDword_ok (am : AddrMode) (v : BitVec 32)
    (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Verified (storeDword am v) := by
  intro inst _ _ s h _ hc g
  let k := 6+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 4 from g)
  have len : (storeDword am v).bytes.length = k := by simp [storeDword,k]; omega
  have step := IRQ.Library.X86Proofs.mov_m32_imm32_step s a [] (by simp) (by decide)
    rfl rfl rfl rfl am hv (AddrContext.legacy s.DS am hx hb).toSeg v
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low) (h.writable guard)
  refine ⟨g,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store (am.addrAt s k) (v.signExtend 32)).bus s.external = _
  rw [ea,BitVec.signExtend_eq]; rfl

theorem ip206cd0 : Site 0x206cd0 (storeDword (.sib 5 (some 0) 2 (.d8 0x90)) 0) :=
  ⟨storeDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

structure Clear (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = if i = 16 then 0x206ce1 else 0x206cd0
  index : y.regs[0] = bump i
  bp : y.regs[5] = 0x123ff10
  user : y.regs[6] = memLoad x.ram 0x123fee0 64
  regs : KeepsRegs [0,6] x.regs y.regs
  zeros : Bytes y.ram 0x123fea0 (4*i) (fun _ => 0)
  frame : Frame outsideOutput x.ram y.ram

variable {x y : View} {i : Nat}

theorem clearStart (pc : x.pc = 0x206cbf) (bp : x.regs[5] = 0x123ff10) :
    Cert 3 x (Clear x 0) := by
  apply Cert.atPc pc
  random_clear_init [bp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,fun _ hj => by omega,Frame.refl _⟩
  · simp [Form.xor_self,bump]
  · simp [bp]
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem clearExtend (hi : i < 16) (h : Clear x i y) :
    Bytes (memStore y.ram (0x123fea0 + bump (4*i)) 0#32) 0x123fea0 (4*(i+1)) (fun _ => 0) := by
  have num := outputNumber hi
  rw [Nat.mul_succ]
  apply Bytes.append
  · refine h.zeros.frame (P := Window 0x123fea0 (4*i))
      (Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_) (by omega) (fun _ hp => hp)
    intro p hp lo up
    unfold Window at hp
    omega
  · intro j hj
    rw [BitVec.ofNat_add,BitVec.ofNat_add]
    refine Eq.trans (memStore_getElem?_self y.ram _ 0#32 (by decide) j hj) ?_
    simp [storedByte]

theorem clearWord (hi : i < 16) (h : Clear x i y) : Cert 4 y (Clear x (i+1)) := by
  have pc : y.pc = 0x206cd0 := h.pc.trans (ite_eq_right (by omega))
  have a : (0x123ff10 : Addr) + bump (4*i) + 0xffffffffffffff90#64 =
      0x123fea0 + bump (4*i) := atDisp _ _ _
  have num := outputNumber hi
  have dst : Inside Workspace (0x123fea0 + bump (4*i)) 4 := by direct_guard [bump]
  apply Cert.atPc pc
  reg_step ip206cd0 with [storeDword]
  · rw [h.index,h.bp,shiftTwo,a]; exact dst
  random_clear_next [h.index,bump_next]
  apply Cert.done
  simp only [h.bp,shiftTwo,a]
  refine ⟨?_,?_,?_,?_,?_,clearExtend hi h,?_⟩
  · exact bump_branch (limit := 16) (i+1) hi (by decide) 0x206cd0 0x206ce1
  · simp
  · simp [h.bp]
  · simp [h.user]
  · intro j hj keep
    have ne : 0 ≠ j := fun e => keep (by simp [e])
    simp [ne]
    exact h.regs j hj keep
  · exact Frame.afterWrite _ _ _ h.frame (by omega) fun _ out lo up =>
      out (by unfold Window; omega)

theorem clearBlock (pc : x.pc = 0x206cbf) (bp : x.regs[5] = 0x123ff10) :
    Cert 67 x (Clear x 16) :=
  (clearStart pc bp).bind fun _ h => Cert.iterate (cost := 4) (limit := 16)
    (Clear x) (fun hi t => clearWord hi t) 16 rfl h

end Kernel.Proofs.Direct.RandomRun
