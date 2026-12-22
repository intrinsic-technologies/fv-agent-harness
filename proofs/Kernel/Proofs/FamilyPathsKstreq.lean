import Kernel.Proofs.FamilyPathsResolveDots
import Kernel.Proofs.SysTransitionPrologue

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Readable64 (a b : Addr) : Prop := ∀ k, k < 64 → Inside Inputs (a+bump k) 1 ∧ Inside Inputs (b+bump k) 1

structure KLoop (x : View) (k : Nat) (y : View) : Prop where
  pc : y.pc = 0x207030
  index : y.regs[1] = bump k
  ax : y.regs[0] = 0
  bp : y.regs[5] = x.regs[4]-8
  sp : y.regs[4] = x.regs[4]-8
  keep : KeepsRegs [0,1,2,4,5] x.regs y.regs
  ram : y.ram = SysTransition.pushed x

structure KDone (x : View) (ret v : Addr) (z : View) : Prop where
  pc : z.pc = ret
  ax : z.regs[0] = v
  sp : z.regs[4] = x.regs[4]+8
  bp : z.regs[5] = x.regs[5]
  keep : KeepsRegs [0,1,2,4,5] x.regs z.regs
  ram : z.ram = SysTransition.pushed x

variable {x y z : View} {k : Nat} {ret : Addr}

theorem ks_enter (pc : x.pc = 0x207020) (stack : Inside Workspace (x.regs[4]-8) 8) :
    Cert 5 x (KLoop x 0) := by
  apply Cert.atPc pc
  slot_step ip207020 with []
  · exact stack
  slot_step ip207021 with []
  slot_step ip207024 with []
  slot_step ip207026 with []
  slot_step ip207028 with []
  apply Cert.done
  refine ⟨rfl,by simp [bump],by simp,by simp,by simp,?_,rfl⟩
  intro l hl free
  simp at free
  simp (disch := omega)

structure KExit (x : View) (ip v : Addr) (y : View) : Prop where
  pc : y.pc = ip
  ax : y.regs[0] = v
  sp : y.regs[4] = x.regs[4]-8
  keep : KeepsRegs [0,1,2,4,5] x.regs y.regs
  ram : y.ram = SysTransition.pushed x

structure KFrame (x : View) (ret : Addr) : Prop where
  push : Inside Workspace (x.regs[4]-8) 8
  slot : Inside Inputs (x.regs[4]-8) 8
  top : Inside Inputs x.regs[4] 8
  apart : Separate (x.regs[4]-8) 8 x.regs[4] 8
  word : memLoad x.ram x.regs[4] 64 = ret
  low : ret.toNat < 2^30

theorem sub8 (a : Addr) : a - 8#64 + 8#64 = a := BitVec.sub_add_cancel a 8#64

theorem KFrame.saved (_f : KFrame x ret) :
    memLoad (SysTransition.pushed x) (x.regs[4]-8) 64 = x.regs[5] :=
  read_back _ _ _ (by decide) (by decide)

theorem KFrame.retWord (f : KFrame x ret) : memLoad (SysTransition.pushed x) x.regs[4] 64 = ret :=
  (read_past _ _ _ _ _ f.apart).trans f.word

theorem ks_ret (f : KFrame x ret) {v : Addr} (h : KExit x 0x207046 v y) :
    Cert 2 y (KDone x ret v) := by
  have saved := f.saved
  have back := f.retWord
  apply Cert.atPc h.pc
  slot_step ip207046 with [h.sp,h.ram]
  · exact f.slot
  refine Cert.retTo ip207047 ret f.low rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · simpa [h.sp,sub8] using f.top
  · simpa [h.sp,h.ram,sub8] using back
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [h.ax]
  · simp [sub8]
  · simpa [h.sp,h.ram] using saved
  · intro l hl free
    simp at free
    simp (disch := omega) [h.keep l hl (by simp; omega)]
  · simp

theorem ks_one (f : KFrame x ret) (h : KExit x 0x207048 0 y) : Cert 3 y (KDone x ret 1) := by
  have saved := f.saved
  have back := f.retWord
  apply Cert.atPc h.pc
  slot_step ip207048 with []
  slot_step ip20704d with [h.sp,h.ram]
  · exact f.slot
  refine Cert.retTo ip20704e ret f.low rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · simpa [h.sp,sub8] using f.top
  · simpa [h.sp,h.ram,sub8] using back
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp
  · simp [sub8]
  · simpa [h.sp,h.ram] using saved
  · intro l hl free
    simp at free
    simp (disch := omega) [h.keep l hl (by simp; omega)]
  · simp

theorem low8 (v : BitVec 8) : (v.setWidth 64).setWidth 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem set2_low (r : Vector Addr 32) (v : BitVec 8) (h : 2 < 32) :
    ((r.set 2 (v.setWidth 64) h)[2]).setWidth 8 = v := by
  simp

theorem breg2 : (byteRegGpr 2#3).toNat = 2 := rfl

def byteA (m : Ram) (a : Addr) (k : Nat) : BitVec 8 := memLoad m (a+bump k) 8

theorem ks_cmp (h : KLoop x k y) (hk : k < 64) (rd : Readable64 x.regs[7] x.regs[6]) :
    Cert 3 y (fun z => z.pc = (if byteA y.ram x.regs[7] k = byteA y.ram x.regs[6] k
        then 0x207039 else 0x207046) ∧
      z.regs[2] = (byteA y.ram x.regs[7] k).setWidth 64 ∧ KeepsRegs [2] y.regs z.regs ∧
      z.ram = y.ram) := by
  have di := h.keep 7 (by decide) (by decide)
  have si := h.keep 6 (by decide) (by decide)
  apply Cert.atPc h.pc
  slot_step ip207030 with [Direct.Form.read8,h.index,di]
  · exact (rd k hk).1
  slot_step ip207034 with [Direct.Form.cmpRegMem8,Direct.Form.memCmp,Direct.Form.memCmpRegByte,
    h.index,si]
  · exact (rd k hk).2
  refine Cert.jcc ip207037 0x207046 0x207039 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,by simp [byteA],?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,neq_branch]
    by_cases e : byteA y.ram x.regs[7] k = byteA y.ram x.regs[6] k
    · simp_all [byteA]
    · simp_all [byteA]
      intro bad
      apply e
      exact (set2_low y.regs (byteA y.ram x.regs[7] k) (by decide)).symm.trans bad
  · intro l hl free
    simp at free
    simp [Ne.symm free]

theorem ks_zero (pc : y.pc = 0x207039) {v : BitVec 8} (dx : y.regs[2] = v.setWidth 64) :
    Cert 2 y (fun z => z.pc = (if v = 0 then 0x207048 else 0x20703d) ∧ z.regs = y.regs ∧
      z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip207039 with [Direct.Form.test8,Direct.Form.legacyByte,breg2,dx,low8]
  refine Cert.jcc ip20703b 0x207048 0x20703d (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store]
  erw [Direct.PrepParams.test_je]
  by_cases e : v = 0 <;> simp_all

theorem ks_next (pc : y.pc = 0x20703d) (index : y.regs[1] = bump k) (lt : k < 64) :
    Cert 3 y (fun z => z.pc = (if k+1 = 64 then 0x207046 else 0x207030) ∧ z.regs[1] = bump (k+1) ∧
      KeepsRegs [1] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip20703d with [Direct.Form.inc64,index,bump_next]
  slot_step ip207040 with [bump_next]
  refine Cert.jcc ip207044 0x207030 0x207046 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,neq_branch]
    by_cases h63 : k = 63
    · subst h63
      simp [bump]
    · have ne : BitVec.ofNat 64 (k+1) ≠ 64#64 := by
        intro e
        have := congrArg BitVec.toNat e
        simp at this
        omega
      simp [bump,h63,ne]
  · intro l hl free
    have ne : 1 ≠ l := fun eq => free (by simp [eq])
    simp [ne]

def ksCost (m : Ram) (a b : Addr) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, k =>
    if byteA m a k ≠ byteA m b k then 5
    else if byteA m a k = 0 then 8
    else if k+1 = 64 then 10
    else 8 + ksCost m a b fuel (k+1)

def ksRes (m : Ram) (a b : Addr) : Nat → Nat → Addr
  | 0, _ => 0
  | fuel+1, k =>
    if byteA m a k ≠ byteA m b k then 0
    else if byteA m a k = 0 then 1
    else if k+1 = 64 then 0
    else ksRes m a b fuel (k+1)

theorem ks_loop (f : KFrame x ret) (rd : Readable64 x.regs[7] x.regs[6]) :
    ∀ fuel k, 64 ≤ k + fuel → k < 64 → ∀ {y}, KLoop x k y →
      Cert (ksCost (SysTransition.pushed x) x.regs[7] x.regs[6] fuel k) y
        (KDone x ret (ksRes (SysTransition.pushed x) x.regs[7] x.regs[6] fuel k)) := by
  intro fuel
  induction fuel with
  | zero => intro k b lt; omega
  | succ fuel ih =>
    intro k b lt y h
    have mem := h.ram
    by_cases eq : byteA (SysTransition.pushed x) x.regs[7] k = byteA (SysTransition.pushed x) x.regs[6] k
    · by_cases zero : byteA (SysTransition.pushed x) x.regs[7] k = 0
      · rw [ksCost,ite_eq_right (fun hn => hn eq),ite_eq_left zero]
        rw [ksRes,ite_eq_right (fun hn => hn eq),ite_eq_left zero]
        refine (ks_cmp h lt rd).bind (m := 2+3) fun z c => ?_
        obtain ⟨zpc,zdx,zkeep,zram⟩ := c
        rw [mem,ite_eq_left eq] at zpc
        refine (ks_zero zpc zdx).bind fun t c2 => ?_
        obtain ⟨tpc,tregs,tram⟩ := c2
        rw [mem,ite_eq_left zero] at tpc
        refine ks_one f ⟨tpc,?_,?_,?_,?_⟩
        · rw [tregs,zkeep 0 (by decide) (by decide),h.ax]
        · rw [tregs,zkeep 4 (by decide) (by decide),h.sp]
        · intro l hl free
          rw [tregs,zkeep l hl (by simp at free ⊢; omega),h.keep l hl free]
        · rw [tram,zram,h.ram]
      · by_cases last : k+1 = 64
        · rw [ksCost,ite_eq_right (fun hn => hn eq),ite_eq_right zero,ite_eq_left last]
          rw [ksRes,ite_eq_right (fun hn => hn eq),ite_eq_right zero,ite_eq_left last]
          refine (ks_cmp h lt rd).bind (m := 2+(3+2)) fun z c => ?_
          obtain ⟨zpc,zdx,zkeep,zram⟩ := c
          rw [mem,ite_eq_left eq] at zpc
          refine (ks_zero zpc zdx).bind fun t c2 => ?_
          obtain ⟨tpc,tregs,tram⟩ := c2
          rw [mem,ite_eq_right zero] at tpc
          have tix : t.regs[1] = bump k := by
            rw [tregs,zkeep 1 (by decide) (by decide),h.index]
          refine (ks_next tpc tix lt).bind fun u c3 => ?_
          obtain ⟨upc,uix,ukeep,uram⟩ := c3
          rw [ite_eq_left last] at upc
          refine ks_ret f (v := 0) ⟨upc,?_,?_,?_,?_⟩
          · rw [ukeep 0 (by decide) (by decide),tregs,zkeep 0 (by decide) (by decide),h.ax]
          · rw [ukeep 4 (by decide) (by decide),tregs,zkeep 4 (by decide) (by decide),h.sp]
          · intro l hl free
            rw [ukeep l hl (by simp at free ⊢; omega),tregs,
              zkeep l hl (by simp at free ⊢; omega),h.keep l hl free]
          · rw [uram,tram,zram,h.ram]
        · rw [ksCost,ite_eq_right (fun hn => hn eq),ite_eq_right zero,ite_eq_right last]
          rw [ksRes,ite_eq_right (fun hn => hn eq),ite_eq_right zero,ite_eq_right last]
          rw [show 8 + ksCost (SysTransition.pushed x) x.regs[7] x.regs[6] fuel (k+1) =
            3 + (2 + (3 + ksCost (SysTransition.pushed x) x.regs[7] x.regs[6] fuel (k+1))) by omega]
          refine (ks_cmp h lt rd).bind fun z c => ?_
          obtain ⟨zpc,zdx,zkeep,zram⟩ := c
          rw [mem,ite_eq_left eq] at zpc
          refine (ks_zero zpc zdx).bind fun t c2 => ?_
          obtain ⟨tpc,tregs,tram⟩ := c2
          rw [mem,ite_eq_right zero] at tpc
          have tix : t.regs[1] = bump k := by
            rw [tregs,zkeep 1 (by decide) (by decide),h.index]
          refine (ks_next tpc tix lt).bind fun u c3 => ?_
          obtain ⟨upc,uix,ukeep,uram⟩ := c3
          rw [ite_eq_right last] at upc
          refine ih (k+1) (by omega) (by omega) ⟨upc,uix,?_,?_,?_,?_,?_⟩
          · rw [ukeep 0 (by decide) (by decide),tregs,zkeep 0 (by decide) (by decide),h.ax]
          · rw [ukeep 5 (by decide) (by decide),tregs,zkeep 5 (by decide) (by decide),h.bp]
          · rw [ukeep 4 (by decide) (by decide),tregs,zkeep 4 (by decide) (by decide),h.sp]
          · intro l hl free
            rw [ukeep l hl (by simp at free ⊢; omega),tregs,
              zkeep l hl (by simp at free ⊢; omega),h.keep l hl free]
          · rw [uram,tram,zram,h.ram]
    · rw [ksCost,ite_eq_left eq]
      rw [ksRes,ite_eq_left eq]
      refine (ks_cmp h lt rd).bind (m := 2) fun z c => ?_
      obtain ⟨zpc,_,zkeep,zram⟩ := c
      rw [mem,ite_eq_right eq] at zpc
      refine ks_ret f (v := 0) ⟨zpc,?_,?_,?_,?_⟩
      · rw [zkeep 0 (by decide) (by decide),h.ax]
      · rw [zkeep 4 (by decide) (by decide),h.sp]
      · intro l hl free
        rw [zkeep l hl (by simp at free ⊢; omega),h.keep l hl free]
      · rw [zram,h.ram]

theorem kstreq (pc : x.pc = 0x207020) (f : KFrame x ret) (rd : Readable64 x.regs[7] x.regs[6]) :
    Cert (5 + ksCost (SysTransition.pushed x) x.regs[7] x.regs[6] 64 0) x
      (KDone x ret (ksRes (SysTransition.pushed x) x.regs[7] x.regs[6] 64 0)) :=
  (ks_enter pc f.push).bind fun _ h => ks_loop f rd 64 0 (by omega) (by omega) h

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
