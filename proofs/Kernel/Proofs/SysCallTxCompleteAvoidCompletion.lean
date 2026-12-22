import Kernel.Proofs.SysCallTxCompleteAvoidClockCall
import Kernel.Proofs.SysCallTxCompleteExit

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.NanoTime (CallPost)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {K : Addr → Prop} {x u y z : View}

theorem headLoadA (ip : u.pc = 0x2095f7) :
    Kernel.Proofs.Registry.PC.Avoid.Cert K 1 u (fun v => v.pc = 0x2095ff ∧
      v.regs[12] = (memLoad u.ram 0x62a9e4#64 8).setWidth 64 ∧
      (∀ j (hj : j < 32), j ≠ 12 → v.regs[j] = u.regs[j]) ∧ v.ram = u.ram) := by
  refine AvoidCert.issue (mark _ _ ip2095f7 rfl unchanged) ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (u.pc+8+(0x4213e5#32).signExtend 64) 1
    rw [ip,headAddr]
    exact headInside
  change AvoidCert K _ 0 ⟨u.pc+8,Vector.set u.regs 12
    ((memLoad u.ram (u.pc+8+(0x4213e5#32).signExtend 64) 8).setWidth 64),u.flags,u.ram⟩ _
  rw [ip,headAddr]
  refine .done ⟨(show (0x2095f7 : Addr) + 8 = 0x2095ff by decide),by simp,fun j hj ne => ?_,rfl⟩
  simp [Ne.symm ne]

theorem setupA (h : Framed z y) : Kernel.Proofs.Registry.PC.Avoid.Cert K 4 y (Pushed z) := by
  have tx : memLoad y.ram 0x62a9e4#64 8 = memLoad z.ram 0x62a9e4#64 8 := by
    rw [h.ram]
    exact (saved_frame z).load ⟨by decide,by decide,fun p lo hi win => by
      unfold Window at win; simp at lo hi; omega⟩
  have di : y.regs[7] = z.regs[7] := h.keep 7 (by decide) (by decide)
  have first : Kernel.Proofs.Registry.PC.Avoid.Cert K 2 y (fun u => u.pc = 0x2095f7 ∧
      u.regs[3] = z.regs[7] ∧ u.regs[15] = 0x1603000 ∧
      (∀ j (hj : j < 32), j ≠ 3 → j ≠ 15 → u.regs[j] = y.regs[j]) ∧ u.ram = y.ram) := by
    apply AvoidCert.atPc h.pc
    slot_avoid_step (mark _ _ ip2095ee rfl unchanged) with []
    slot_avoid_step (mark _ _ ip2095f1 rfl unchanged) with [Direct.Form.imm32X]
    apply AvoidCert.done
    refine ⟨by simp,?_,by simp,?_,by simp⟩
    · simp; exact di
    · intro j hj a b
      simp [Ne.symm a,Ne.symm b]
  refine first.bind (k := 2) fun u hu => ?_
  obtain ⟨upc,u3,u15,ukeep,uram⟩ := hu
  refine (headLoadA upc).bind (k := 1) fun v hv => ?_
  obtain ⟨vpc,v12,vkeep,vram⟩ := hv
  apply AvoidCert.atPc vpc
  slot_avoid_step (mark _ _ ip2095ff rfl unchanged) with [Direct.Form.imm32X]
  apply AvoidCert.done
  have k4 : v.regs[4] = 0x123fee0 := by
    rw [vkeep 4 (by decide) (by decide),ukeep 4 (by decide) (by decide) (by decide)]; exact h.sp
  have k5 : v.regs[5] = 0x123ff10 := by
    rw [vkeep 5 (by decide) (by decide),ukeep 5 (by decide) (by decide) (by decide)]; exact h.bp
  have k3 : v.regs[3] = z.regs[7] := by rw [vkeep 3 (by decide) (by decide)]; exact u3
  have k15 : v.regs[15] = 0x1603000 := by rw [vkeep 15 (by decide) (by decide)]; exact u15
  have k12 : v.regs[12] = (memLoad z.ram 0x62a9e4#64 8).setWidth 64 := by
    rw [v12,uram,tx]
  refine ⟨by simp,?_,?_,?_,?_,by simp,?_,?_,?_⟩
  · simp; exact k4
  · simp; exact k5
  · simp; exact k3
  · simp; exact k12
  · simp; exact k15
  · intro j hj keep
    simp at keep
    obtain ⟨a3,a4,a5,a12,a13,a15⟩ := keep
    simp [Ne.symm a13]
    rw [vkeep j hj a12,ukeep j hj a3 a15]
    exact h.keep j hj (by simp; omega)
  · simp; rw [vram,uram]; exact h.ram

theorem entryAvoid (hK : ∀ q, K q → ¬ Window 0x123fec8 0x50 q)
    (pc : z.pc = 0x2095e0) (sp : z.regs[4] = 0x123ff18)
    (nz : Direct.NanoTime.mhz z.ram ≠ 0) : Kernel.Proofs.Registry.PC.Avoid.Cert K 33 z (Poll z) := by
  refine ((framedA hK pc sp).bind (k := 4) fun _ h => setupA h).bind (k := 21) ?_
  intro y h
  have rate : Direct.NanoTime.mhz y.ram = Direct.NanoTime.mhz z.ram := by
    rw [h.ram]
    exact (saved_frame z).load ⟨by decide,by decide,fun p lo hi win => by
      unfold Window at win; simp at lo hi; omega⟩
  have first : Direct.NanoTime.boot y.ram = Direct.NanoTime.boot z.ram := by
    rw [h.ram]
    exact (saved_frame z).load ⟨by decide,by decide,fun p lo hi win => by
      unfold Window at win; simp at lo hi; omega⟩
  refine (invokeA hK site209605 rfl h.pc h.sp (by rw [rate]; exact nz)).bind (k := 2) ?_
  rintro c ⟨tick,post⟩
  have k (j : Nat) (hj : j < 32) (ne : j ∉ [0,1,2,6]) : c.regs[j] = y.regs[j] :=
    post.regs j hj ne
  apply AvoidCert.atPc post.pc
  slot_avoid_step (mark _ _ ip20960a rfl unchanged) with []
  slot_avoid_step (mark _ _ ip20960d rfl unchanged) with [Direct.Form.nop]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,⟨tick,?_⟩,?_⟩
  · simp; rw [post.sp]; try rfl
  · simp; rw [k 5 (by decide) (by decide),h.bp]; try rfl
  · simp; rw [k 3 (by decide) (by decide),h.bx]; try rfl
  · simp; rw [k 12 (by decide) (by decide),h.r12]; try rfl
  · simp; rw [k 13 (by decide) (by decide),h.r13]; try rfl
  · simp; rw [k 15 (by decide) (by decide),h.r15]; try rfl
  · simp; rw [post.ax,first,rate]
  · rw [← h.ram]; exact post.frame

theorem statusWordA (ip : x.pc = 0x20964a) :
    Kernel.Proofs.Registry.PC.Avoid.Cert K 1 x (fun y => y.pc = (if condHolds 5
      (StatusFlags.ofRFLAGS x.flags) then 0x20965d else 0x20964c) ∧ y.regs = x.regs ∧ y.ram = x.ram) :=
  AvoidCert.jcc (mark _ _ ip20964a rfl unchanged) 0x20965d 0x20964c (by decide +kernel) rfl
    (by decide) ip (.done ⟨rfl,rfl,rfl⟩)

theorem statusByteA (ip : x.pc = 0x209652) :
    Kernel.Proofs.Registry.PC.Avoid.Cert K 1 x (fun y => y.pc = (if condHolds 5
      (StatusFlags.ofRFLAGS x.flags) then 0x20965d else 0x209654) ∧ y.regs = x.regs ∧ y.ram = x.ram) :=
  AvoidCert.jcc (mark _ _ ip209652 rfl unchanged) 0x20965d 0x209654 (by decide +kernel) rfl
    (by decide) ip (.done ⟨rfl,rfl,rfl⟩)

theorem statusLastA (ip : x.pc = 0x20965b) :
    Kernel.Proofs.Registry.PC.Avoid.Cert K 1 x (fun y => y.pc = (if condHolds 4
      (StatusFlags.ofRFLAGS x.flags) then 0x209680 else 0x20965d) ∧ y.regs = x.regs ∧ y.ram = x.ram) :=
  AvoidCert.jcc (mark _ _ ip20965b rfl unchanged) 0x209680 0x20965d (by decide +kernel) rfl
    (by decide) ip (.done ⟨rfl,rfl,rfl⟩)

theorem avoidHead (hK : ∀ q, K q → ¬ Window 0x62a9e4 2 q) (v : BitVec 16) :
    Avoids K (Write.store 0x62a9e4#64 v).journal := by
  refine .store (.store ?_ ?_) ?_ (by decide)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp k
    exact hK p k (by unfold Window at hp ⊢; simp at hp; omega)

theorem incHeadA (hK : ∀ q, K q → ¬ Window 0x62a9e4 2 q) (ip : u.pc = 0x209680) :
    Kernel.Proofs.Registry.PC.Avoid.Cert K 1 u (fun v => v.pc = 0x209687 ∧ v.regs = u.regs ∧
      v.ram = memStore u.ram 0x62a9e4#64
        (incSpec (StatusFlags.ofRFLAGS u.flags) (memLoad u.ram 0x62a9e4#64 16)).1) := by
  refine AvoidCert.issue (mark _ _ ip209680 rfl unchanged) ip ?_ (fun _ => ?_) fun _ => ?_
  · change Inside Workspace (u.pc+7+(0x42135d#32).signExtend 64) 2
    rw [ip,tailAddr]
    exact headStore
  · change Avoids K (Write.store (u.pc+7+(0x42135d#32).signExtend 64)
      (incSpec (StatusFlags.ofRFLAGS u.flags)
        (memLoad u.ram (u.pc+7+(0x42135d#32).signExtend 64) 16)).1).journal
    rw [ip,tailAddr]
    exact avoidHead hK _
  change AvoidCert K _ 0 ⟨u.pc+7,u.regs,(incSpec (StatusFlags.ofRFLAGS u.flags)
      (memLoad u.ram (u.pc+7+(0x42135d#32).signExtend 64) 16)).2.store u.flags,
    memStore u.ram (u.pc+7+(0x42135d#32).signExtend 64) (incSpec (StatusFlags.ofRFLAGS u.flags)
      (memLoad u.ram (u.pc+7+(0x42135d#32).signExtend 64) 16)).1⟩ _
  rw [ip,tailAddr]
  exact .done ⟨(show (0x209680 : Addr) + 7 = 0x209687 by decide),rfl,rfl⟩

theorem joinEpilogueA (ip : x.pc = 0x209687) :
    Kernel.Proofs.Registry.PC.Avoid.Cert K 1 x (fun y => y.pc = 0x20966e ∧ y.regs = x.regs ∧
      y.ram = x.ram) :=
  AvoidCert.jump (mark _ _ ip209687 rfl unchanged) 0x20966e (by decide +kernel) (by decide) ip
    (.done ⟨rfl,rfl,rfl⟩)

theorem epilogueA (ip : x.pc = 0x20966e) (sp : x.regs[4] = 0x123fee0)
    (ret : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Kernel.Proofs.Registry.PC.Avoid.Cert K 9 x (Epi x) := by
  have src : Inside Inputs (0x123fee0 : Addr) 64 :=
    (DwordCompare.Area.inside ⟨by decide,by decide⟩).mono fun _ => Workspace.input
  apply AvoidCert.atPc ip
  slot_avoid_step (mark _ _ ip20966e rfl unchanged) with []
  slot_avoid_step (mark _ _ ip209671 rfl unchanged) with [sp]
  slot_avoid_step (mark _ _ ip209675 rfl unchanged) with [BitVec.add_assoc]
  · exact src.sub 8 8 (by decide)
  slot_avoid_step (mark _ _ ip209676 rfl unchanged) with [BitVec.add_assoc]
  · exact src.sub 16 8 (by decide)
  slot_avoid_step (mark _ _ ip209678 rfl unchanged) with [BitVec.add_assoc]
  · exact src.sub 24 8 (by decide)
  slot_avoid_step (mark _ _ ip20967a rfl unchanged) with [BitVec.add_assoc]
  · exact src.sub 32 8 (by decide)
  slot_avoid_step (mark _ _ ip20967c rfl unchanged) with [BitVec.add_assoc]
  · exact src.sub 40 8 (by decide)
  slot_avoid_step (mark _ _ ip20967e rfl unchanged) with [BitVec.add_assoc]
  · exact src.sub 48 8 (by decide)
  refine AvoidCert.retTo (mark _ _ ip20967f rfl unchanged) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact src.sub 56 8 (by decide)
  · exact ret
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals first
    | (simp; done)
    | (intro j hj keep
       simp at keep
       simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2.1,
         Ne.symm keep.2.2.2.2.1,Ne.symm keep.2.2.2.2.2.1,Ne.symm keep.2.2.2.2.2.2.1,
         Ne.symm keep.2.2.2.2.2.2.2])

theorem movEdiA (ip : x.pc = 0x20965d) :
    Kernel.Proofs.Registry.PC.Avoid.Cert K 1 x (fun y => y.pc = 0x209662 ∧ y.regs[7] = 1 ∧
      (∀ j (hj : j < 32), j ≠ 7 → y.regs[j] = x.regs[j]) ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (mark _ _ ip20965d rfl unchanged) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp,fun j hj ne => ?_,rfl⟩
  simp [Ne.symm ne]

theorem callStopA (hK : ∀ q, K q → ¬ Window 0x123fec8 0x50 q) (ip : y.pc = 0x209662)
    (sp : y.regs[4] = 0x123fee0) :
    Kernel.Proofs.Registry.PC.Avoid.Cert K 1 y (fun v => v.pc = 0x209420 ∧ v.regs = y.put 4 (y.sp-8) ∧
      v.ram = memStore y.ram (y.sp-8) (0x209667 : Addr)) := by
  have s : y.sp = 0x123fee0 := sp
  refine AvoidCert.call (mark _ _ ip209662 rfl unchanged) 0x209420 0x209667 (by decide +kernel)
    (by decide) (by decide) ip ?_ ?_ (.done ⟨rfl,rfl,rfl⟩)
  · rw [s]; exact stack8 (by decide) (by decide)
  · rw [s]; exact avoidScratch hK _ (by decide) (by decide) _

theorem failCutA (hK : ∀ q, K q → ¬ Window 0x123fec8 0x50 q) (ip : x.pc = 0x20965d)
    (sp : x.regs[4] = 0x123fee0) : Kernel.Proofs.Registry.PC.Avoid.Cert K 2 x (Cut x) := by
  refine (movEdiA ip).bind (k := 1) fun y h => ?_
  obtain ⟨ypc,y7,ykeep,yram⟩ := h
  have ysp : y.regs[4] = 0x123fee0 := (ykeep 4 (by decide) (by decide)).trans sp
  have s : y.sp = 0x123fee0 := ysp
  refine (callStopA hK ypc ysp).weaken fun v hv => ?_
  obtain ⟨vpc,vregs,vram⟩ := hv
  have down : (0x123fee0 : Addr) - 8 = 0x123fed8 := by decide
  refine ⟨vpc,?_,?_,?_,?_⟩
  · rw [vregs,s,down]
    simp [View.put]
  · rw [vregs]
    simp [View.put]
    exact y7
  · intro j hj keep
    simp at keep
    rw [vregs]
    simp [View.put,Ne.symm keep.1]
    exact ykeep j hj keep.2
  · rw [vram,s,down,yram]

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
