import Kernel.Proofs.NicBarAqPath
import Kernel.Proofs.NicAdminAqOwner

namespace Kernel.Proofs.Direct.NicBar.AqPath
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees FlowCert NicAdmin.Submit
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x : View} {h i n : Nat} {a : Addr}

theorem header (pc : x.pc = 0x209db9) (hh : h < 13)
    (offset : x.regs[0] = bump (h*64)) (di : x.regs[7] = a)
    (buf : Inside Workspace a 64) : AqPath 6 x := by
  apply AqPath.atPc pc
  refine .issue (.inr dma209db9) rfl ?_ ?_ fun _ => ?_
  · change Inside Dma (x.regs[0] + 0x1601000#64) 2
    rw [offset,entryAdd hh]
    simpa using (adminInside h).sub 0 2 (by decide)
  · intro _ m
    change Frame AqByte m (memStore m (x.regs[0] + 0x1601000#64) (x.regs[13].setWidth 16))
    rw [offset,entryAdd hh]
    simpa [bump] using store h 0 m (x.regs[13].setWidth 16) (by decide)
  change AqPath 5 ⟨0x209dc1,x.regs,x.flags,
    memStore x.ram (x.regs[0]+0x1601000) (x.regs[13].setWidth 16)⟩
  refine read ip209dc1 rfl ?_ (fun _ => rfl) fun _ => ?_
  all_goals try direct_regs [Form.read8,di]
  · exact (buf.sub 2 1 (by decide)).mono fun _ hp => .inl hp
  refine .issue (.inr dma209dc5) rfl ?_ ?_ fun _ => ?_
  · direct_regs [dma8,Form.store8,offset,entryOpcode hh]
    exact (adminInside h).sub 2 1 (by decide)
  · intro _ m
    direct_regs [dma8,Form.store8,Write.ram,offset,entryOpcode hh]
    exact store h 2 m _ (by decide)
  refine read ip209dcb rfl trivial (fun _ => rfl) fun _ => ?_
  refine read ip209dd1 rfl trivial (fun _ => rfl) fun _ => ?_
  exact read ip209dd6 rfl trivial (fun _ => rfl) fun _ => .done

theorem owner (pc : x.pc = 0x209def) (hh : h < 13) (si : x.regs[6] = 0x1601000)
    (tag : x.regs[13] = bump h) (di : x.regs[7] = a)
    (buf : Inside Workspace a 64) : AqPath 4 x := by
  apply AqPath.atPc pc
  refine read ip209def rfl ?_ (fun _ => rfl) fun _ => ?_
  all_goals try direct_regs [Form.read8,di]
  · exact (buf.sub 3 1 (by decide)).mono fun _ hp => .inl hp
  refine read ip209df3 rfl ?_ (fun _ => rfl) fun _ => ?_
  all_goals try direct_regs [Form.move32X,tag]
  refine read ip209df6 rfl ?_ (fun _ => rfl) fun _ => ?_
  all_goals try direct_regs [PrepPci.shl32]
  have write {v : View} (rip : v.pc = 0x209df9) (base : v.regs[6] = 0x1601000)
      (cx : v.regs[1] = bump (h*64)) : AqPath 1 v := by
    have addr := ownerAddress hh base cx
    refine .issue (.inr dma209df9) rip ?_ ?_ fun _ => .done
    · change Inside Dma (v.ea (.sib 6 (some 1) 0 (.d8 3)) 4) 1
      rw [addr]
      exact (adminInside h).sub 3 1 (by decide)
    · intro _ m
      change Frame AqByte m (memStore m (v.ea (.sib 6 (some 1) 0 (.d8 3)) 4)
        (v.regs[0].setWidth 8))
      rw [addr]
      exact store h 3 m _ (by decide)
  refine write rfl (by simp [si]) ?_
  simp only [Vector.getElem_set_self]
  exact shifted hh _ _ _

private theorem branch {cc : BitVec 4} {d : BitVec 8} {pc : Addr}
    (site : Site pc (Form.jcc cc d)) (dst fall : Addr)
    (hd : pc+2+d.signExtend 64 = dst) (hf : pc+2 = fall) (low : dst.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : AqPath n {x with pc := if condHolds cc (StatusFlags.ofRFLAGS x.flags)
      then dst else fall}) : AqPath (n+1) x := by
  refine read site ip ?_ (fun _ => rfl) fun _ => ?_
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]
    exact fun _ => low
  · change AqPath n {x with pc := if condHolds cc (StatusFlags.ofRFLAGS x.flags) then
        x.pc + 2 + d.signExtend 64 else x.pc+2}
    rw [ip,hd,hf]
    exact cont

private theorem advanceIndex (pc : x.pc = 0x209de6) (idx : x.regs[1] = bump i) (hi : i < 16)
    (cont : ∀ y : View, y.pc = (if i+1 = 16 then 0x209def else 0x209de0) →
      y.regs[0] = x.regs[0] → y.regs[1] = bump (i+1) → y.regs[7] = x.regs[7] → AqPath n y) :
    AqPath (n+3) x := by
  apply AqPath.atPc pc
  refine read ip209de6 rfl ?_ (fun _ => rfl) fun _ => ?_
  all_goals try direct_regs [idx,bump_next]
  refine read ip209de9 rfl ?_ (fun _ => rfl) fun _ => ?_
  all_goals try direct_normalize
  refine branch ip209ded 0x209de0 0x209def (by decide +kernel)
    (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  refine cont _ ?_ (by simp) (by simp) (by simp)
  exact bump_branch (limit := 16) (i+1) hi (by decide) _ _

theorem body (pc : x.pc = 0x209de0) (ax : x.regs[0] = Tx.adminSqEntryAddr h)
    (cx : x.regs[1] = 1) (di : x.regs[7] = a) (safe : Inside Workspace a 64) :
    AqPath 75 x := by
  have loop (left j : Nat) (count : j + left = 16) (v : View)
      (rip : v.pc = if j = 16 then 0x209def else 0x209de0)
      (dst : v.regs[0] = Tx.adminSqEntryAddr h) (idx : v.regs[1] = bump j)
      (src : v.regs[7] = a) : AqPath (5*left) v := by
    induction left generalizing j v with
    | zero => exact .done
    | succ l ih =>
      have hi : j < 16 := by omega
      rw [Nat.mul_succ]
      apply AqPath.atPc (rip.trans (ite_eq_right (Nat.ne_of_lt hi)))
      refine read ip209de0 rfl ?_ (fun _ => rfl) fun _ => ?_
      · have rd : Inside Workspace (dword a j) 4 := safe.sub _ _ (by omega)
        simp [Form.load32,View.ea,View.reg,Disp.value,src,idx,scaled4]
        exact rd.mono fun _ hp => .inl hp
      direct_normalize
      refine .issue (.inr dma209de3) rfl ?_ ?_ fun _ => ?_
      · simp [dma32,View.ea,View.reg,Disp.value,dst,idx,scaled4]
        exact (adminInside h).sub (4*j) 4 (by omega)
      · intro _ m
        simp [dma32,Form.store32,Write.ram,View.ea,View.reg,Disp.value,dst,idx,scaled4]
        exact store h (4*j) m _ (by omega)
      simp only [dma32]
      direct_normalize
      refine advanceIndex rfl (by simp [idx]) hi fun y atY ya yc yd => ?_
      exact ih (j+1) (by omega) y atY (by simpa [dst] using ya) yc (by simpa [src] using yd)
  exact loop 15 1 rfl x pc ax cx di

end Kernel.Proofs.Direct.NicBar.AqPath
