import Kernel.Proofs.FamilyPathsKstreq

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def nameField (i : Nat) : Addr := inodeAddr i + 40#64

theorem nameField_id (i : Nat) : nameField i + 18446744073709551576#64 = inodeAddr i := by
  unfold nameField
  rw [BitVec.add_assoc]
  simp

theorem nameField_parent (i : Nat) : nameField i + 18446744073709551600#64 = inodeAddr i + 24#64 := by
  unfold nameField
  rw [BitVec.add_assoc]
  simp

theorem nameField_nlink (i : Nat) : nameField i + 18446744073709551604#64 = inodeAddr i + 28#64 := by
  unfold nameField
  rw [BitVec.add_assoc]
  simp

def ctr (i : Nat) : Addr := BitVec.ofNat 64 (18446744073709551360 + i)

theorem ctr_next (i : Nat) : ctr i + 1#64 = ctr (i+1) := by
  unfold ctr
  rw [← BitVec.ofNat_add]
  rfl

theorem nameField_next (i : Nat) : nameField i + 0x2068#64 = nameField (i+1) := by
  unfold nameField inodeAddr
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem breg1 : (byteRegGpr 1#3).toNat = 1 := rfl

theorem inc_cond (f : StatusFlags) (v : Addr) : condHolds 5 (incSpec f v).2 = !(v + 1 == 0) := rfl

variable {x y z : View} {i : Nat} {cur : BitVec 32}

theorem lk_id (hi : i < 256) (pc : y.pc = 0x204110) (r14 : y.regs[14] = nameField i) :
    Cert 3 y (fun z => z.pc = (if inoId y.ram i = 0 then 0x204170 else 0x204119) ∧
      z.regs[2].setWidth 8 = 1 ∧ KeepsRegs [2] y.regs z.regs ∧ z.ram = y.ram) := by
  have area := FsRecovery.Inode.inode hi
  apply Cert.atPc pc
  slot_step ip204110 with [PrepCert.Form.immByte,Direct.PrepParams.byteWrite]
  slot_step ip204112 with [Direct.Form.cmpMem8,r14,nameField_id]
  · simpa using (area.sub 0 8 (by decide)).mono fun _ => Workspace.input
  refine Cert.jcc ip204117 0x204170 0x204119 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    erw [Direct.PrepParams.cmp_je]
    by_cases e : inoId y.ram i = 0 <;> simp_all [inoId]
  · simp [X86Proofs.setWidth_mergeGPR8]
  · intro l hl free
    simp at free
    simp [Ne.symm free]

theorem lk_nlink (hi : i < 256) (pc : y.pc = 0x204119) (r14 : y.regs[14] = nameField i) :
    Cert 2 y (fun z => z.pc = (if inoNlink y.ram i = 0 then 0x204180 else 0x204120) ∧
      z.regs = y.regs ∧ z.ram = y.ram) := by
  have area := FsRecovery.Inode.inode hi
  apply Cert.atPc pc
  slot_step ip204119 with [Direct.DwordCompare.imm8X,Direct.DwordCompare.loadFlags,r14,
    nameField_nlink]
  · exact (area.sub 28 4 (by decide)).mono fun _ => Workspace.input
  refine Cert.jcc ip20411e 0x204180 0x204120 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store]
  erw [Direct.PrepParams.cmp_je]
  by_cases e : inoNlink y.ram i = 0 <;> simp_all [inoNlink]

theorem lk_parent (hi : i < 256) (pc : y.pc = 0x204120) (r14 : y.regs[14] = nameField i)
    (r8 : y.regs[8] = cur.setWidth 64) :
    Cert 2 y (fun z => z.pc = (if inoParent y.ram i = cur then 0x204126 else 0x204170) ∧
      z.regs = y.regs ∧ z.ram = y.ram) := by
  have area := FsRecovery.Inode.inode hi
  apply Cert.atPc pc
  slot_step ip204120 with [Direct.DwordCompare.memRegX,Direct.DwordCompare.loadFlags,r14,r8,
    nameField_parent,zext32_low]
  · exact (area.sub 24 4 (by decide)).mono fun _ => Workspace.input
  refine Cert.jcc ip204124 0x204170 0x204126 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,neq_branch]
  by_cases e : inoParent y.ram i = cur <;> simp_all [inoParent]

theorem lk_skip (pc : y.pc = 0x204170) :
    Cert 3 y (fun z => z.pc = 0x204186 ∧ KeepsRegs [1] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip204170 with [PrepCert.Form.immByte,Direct.PrepParams.byteWrite]
  slot_step ip204172 with [Direct.Form.test8,Direct.Form.legacyByte,breg1]
  refine Cert.jcc ip204174 0x204186 0x204176 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,rfl⟩
  · simp [X86Proofs.setWidth_mergeGPR8]
    rfl
  · intro l hl free
    simp at free
    simp [Ne.symm free]

theorem lk_unlinked (pc : y.pc = 0x204180) :
    Cert 3 y (fun z => z.pc = 0x204186 ∧ KeepsRegs [1] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip204180 with [PrepCert.Form.immByte,Direct.PrepParams.byteWrite]
  slot_step ip204182 with [Direct.Form.test8,Direct.Form.legacyByte,breg1]
  refine Cert.jcc ip204184 0x2041c9 0x204186 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,rfl⟩
  · simp [X86Proofs.setWidth_mergeGPR8]
    rfl
  · intro l hl free
    simp at free
    simp [Ne.symm free]

theorem lk_advance (pc : y.pc = 0x204186) (r14 : y.regs[14] = nameField i)
    (r15 : y.regs[15] = ctr i) (hi : i < 256) :
    Cert 3 y (fun z => z.pc = (if i+1 = 256 then 0x204196 else 0x204110) ∧
      z.regs[14] = nameField (i+1) ∧ z.regs[15] = ctr (i+1) ∧
      KeepsRegs [14,15] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip204186 with [Direct.Form.addImm32,r14,nameField_next]
  slot_step ip20418d with [Direct.Form.inc64,r15,ctr_next]
  refine Cert.jcc32 ip204190 0x204110 0x204196 (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,inc_cond]
    by_cases e : i = 255
    · subst e
      decide
    · have ne : ctr i + 1#64 ≠ 0#64 := by
        rw [ctr_next]
        unfold ctr
        intro h
        have := congrArg BitVec.toNat h
        simp at this
        omega
      simp [ne,e]
  · simp
  · simp
  · intro l hl free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

theorem ksCost_congr {m m' : Ram} {a b : Addr}
    (h : ∀ k, k < 64 → byteA m a k = byteA m' a k ∧ byteA m b k = byteA m' b k) :
    ∀ fuel k, k + fuel ≤ 64 → ksCost m a b fuel k = ksCost m' a b fuel k := by
  intro fuel
  induction fuel with
  | zero => intro k _; rfl
  | succ fuel ih =>
    intro k bound
    obtain ⟨ha,hb⟩ := h k (by omega)
    simp only [ksCost,ha,hb]
    rw [ih (k+1) (by omega)]

theorem ksRes_congr {m m' : Ram} {a b : Addr}
    (h : ∀ k, k < 64 → byteA m a k = byteA m' a k ∧ byteA m b k = byteA m' b k) :
    ∀ fuel k, k + fuel ≤ 64 → ksRes m a b fuel k = ksRes m' a b fuel k := by
  intro fuel
  induction fuel with
  | zero => intro k _; rfl
  | succ fuel ih =>
    intro k bound
    obtain ⟨ha,hb⟩ := h k (by omega)
    simp only [ksRes,ha,hb]
    rw [ih (k+1) (by omega)]

attribute [local irreducible] ksCost ksRes

theorem kstreq' {x : View} {ret : Addr} {c : Nat} (pc : x.pc = 0x207020) (f : KFrame x ret)
    (rd : Readable64 x.regs[7] x.regs[6])
    (hc : ksCost (SysTransition.pushed x) x.regs[7] x.regs[6] 64 0 = c) {v : Addr}
    (hv : ksRes (SysTransition.pushed x) x.regs[7] x.regs[6] 64 0 = v) :
    Cert (c + 5) x (KDone x ret v) := by
  rw [Nat.add_comm]
  exact hv ▸ hc ▸ kstreq pc f rd

structure CallStack (r : Addr) : Prop where
  ret : Inside Workspace (r-8) 8
  retIn : Inside Inputs (r-8) 8
  push : Inside Workspace (r-8-8) 8
  pushIn : Inside Inputs (r-8-8) 8
  apart : Separate (r-8-8) 8 (r-8) 8
  far1 : ∀ p : Addr, p.toNat < 0x62a000 → Separate (r-8) 8 p 1
  far2 : ∀ p : Addr, p.toNat < 0x62a000 → Separate (r-8-8) 8 p 1
  hiRet : 0x1220000 ≤ (r-8).toNat ∧ (r-8).toNat + 8 ≤ 0x1240000
  hiPush : 0x1220000 ≤ (r-8-8).toNat ∧ (r-8-8).toNat + 8 ≤ 0x1240000

theorem lk_call (pc : y.pc = 0x204126) (cs : CallStack y.regs[4])
    (r14 : y.regs[14] = nameField i) (rd : Readable64 (nameField i) y.regs[3])
    (low : ∀ k, k < 64 → (nameField i + bump k).toNat < 0x62a000 ∧
      (y.regs[3] + bump k).toNat < 0x62a000) :
    Cert (ksCost y.ram (nameField i) y.regs[3] 64 0 + 9) y (fun z => z.pc = 0x204134 ∧
      z.regs[0] = ksRes y.ram (nameField i) y.regs[3] 64 0 ∧ z.regs[4] = y.regs[4] ∧ z.regs[5] = y.regs[5] ∧
      z.regs[3] = y.regs[9] ∧ KeepsRegs [0,1,2,3,4,5,6,7] y.regs z.regs ∧
      z.ram = memStore (memStore y.ram (y.regs[4]-8) (0x204134 : Addr)) (y.regs[4]-8-8) y.regs[5]) := by
  apply Cert.atPc pc
  slot_step ip204126 with [r14]
  slot_step ip204129 with []
  slot_step ip20412c with []
  slot_step ip20412f with []
  · exact cs.ret
  have agree : ∀ k, k < 64 →
      byteA y.ram (nameField i) k = byteA (memStore (memStore y.ram (y.regs[4]-8) (0x204134 : Addr))
        (y.regs[4]-8-8) y.regs[5]) (nameField i) k ∧
      byteA y.ram y.regs[3] k = byteA (memStore (memStore y.ram (y.regs[4]-8) (0x204134 : Addr))
        (y.regs[4]-8-8) y.regs[5]) y.regs[3] k := by
    intro k hk
    obtain ⟨l1,l2⟩ := low k hk
    simp only [byteA]
    constructor
    · rw [read_past _ _ _ _ _ (by simpa using cs.far2 _ l1),
        read_past _ _ _ _ _ (by simpa using cs.far1 _ l1)]
    · rw [read_past _ _ _ _ _ (by simpa using cs.far2 _ l2),
        read_past _ _ _ _ _ (by simpa using cs.far1 _ l2)]
  refine (kstreq' (ret := 0x204134) (v := ksRes y.ram (nameField i) y.regs[3] 64 0) rfl
    ⟨?_,?_,?_,?_,?_,by decide⟩ ?_ ?_ ?_).weaken fun z d => ?_
  · simpa using cs.push
  · simpa using cs.pushIn
  · simpa using cs.retIn
  · simpa using cs.apart
  · simpa using read_back (y.ram) (y.regs[4]-8) (0x204134 : Addr) (by decide) (by decide)
  · simpa using rd
  · symm
    simp [SysTransition.pushed]
    exact ksCost_congr agree 64 0 (by omega)
  · symm
    simp [SysTransition.pushed]
    exact ksRes_congr agree 64 0 (by omega)
  · refine ⟨d.pc,d.ax,?_,?_,?_,?_,?_⟩
    · rw [d.sp]; simp [sub8]
    · rw [d.bp]; simp
    · rw [d.keep 3 (by decide) (by decide)]; simp
    · intro l hl free
      rw [d.keep l hl (by simp at free ⊢; omega)]
      simp at free
      simp (disch := omega)
    · rw [d.ram]
      simp [SysTransition.pushed]

theorem frame135 (s : Addr) : s + 176#64 + 18446744073709551575#64 = (s + 135 : Addr) := by
  rw [BitVec.add_assoc]; rfl
theorem frame128 (s : Addr) : s + 176#64 + 18446744073709551568#64 = (s + 128 : Addr) := by
  rw [BitVec.add_assoc]; rfl
theorem frame88 (s : Addr) : s + 176#64 + 18446744073709551528#64 = (s + 88 : Addr) := by
  rw [BitVec.add_assoc]; rfl
theorem frame104 (s : Addr) : s + 176#64 + 18446744073709551544#64 = (s + 104 : Addr) := by
  rw [BitVec.add_assoc]; rfl

theorem ctr_base (i : Nat) : ctr i + 0x100#64 = bump i := by
  unfold ctr bump
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

variable {s : Addr} {f : BitVec 8} {a : Addr}

structure Restored (z : View) (s : Addr) (f : BitVec 8) (cur : BitVec 32) (a : Addr) (t : View) :
    Prop where
  pc : t.pc = 0x204150
  flag : t.regs[11] = f.setWidth 64
  cur : t.regs[8] = cur.setWidth 64
  name : t.regs[3] = a
  saved : t.regs[9] = z.regs[3]
  r10 : t.regs[10] = 1
  cl : t.regs[1].setWidth 8 = 1
  dl : t.regs[2].setWidth 8 = 1
  zf : condHolds 4 (StatusFlags.ofRFLAGS t.flags) = (z.regs[0].setWidth 32 == 0)
  keep : KeepsRegs [1,2,3,8,9,10,11] z.regs t.regs
  ram : t.ram = z.ram

theorem lk_restore (pc : z.pc = 0x204134) (st : Stack s) (bp : z.regs[5] = s+176)
    (fl : memLoad z.ram (s+135) 8 = f) (cw : memLoad z.ram (s+128) 32 = cur)
    (nm : memLoad z.ram (s+88) 64 = a) : Cert 8 z (Restored z s f cur a) := by
  have p135 := frame135 s
  have p128 := frame128 s
  have p88 := frame88 s
  have fl' : memLoad z.ram (s + 135#64) 8 = f := fl
  have cw' : memLoad z.ram (s + 128#64) 32 = cur := cw
  have nm' : memLoad z.ram (s + 88#64) 64 = a := nm
  apply Cert.atPc pc
  slot_step ip204134 with [PrepCert.Form.immByte,Direct.PrepParams.byteWrite]
  slot_step ip204136 with [Direct.Form.read8X,Direct.Form.zeroLoad,bp,p135,fl]
  · exact (st.area.sub 135 1 (by decide)).mono fun _ => Workspace.input
  slot_step ip20413b with []
  slot_step ip204141 with []
  slot_step ip204144 with [Direct.Form.load32X,Direct.Form.zeroLoad,bp,p128,cw]
  · exact (st.area.sub 128 4 (by decide)).mono fun _ => Workspace.input
  slot_step ip204148 with [bp,p88,nm]
  · exact (st.area.sub 88 8 (by decide)).mono fun _ => Workspace.input
  slot_step ip20414c with [PrepCert.Form.immByte,Direct.PrepParams.byteWrite]
  slot_step ip20414e with [Direct.Form.test32,Direct.PrepMap.test32]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp [fl']
  · simp [cw']
  · simp [nm']
  · simp
  · simp
  · simp [X86Proofs.setWidth_mergeGPR8]
  · simp [X86Proofs.setWidth_mergeGPR8]
  · simp only [StatusFlags.ofRFLAGS_store]
    erw [Direct.PrepParams.test_je]
  · intro l hl free
    simp at free
    simp (disch := omega)

theorem lk_nomatch {t : View} (h : Restored z s f cur a t) (zero : z.regs[0] = 0) :
    Cert 3 t (fun u => u.pc = 0x204186 ∧ u.regs = t.regs ∧ u.ram = t.ram) := by
  have zf := h.zf
  rw [zero] at zf
  apply Cert.atPc h.pc
  refine Cert.jcc ip204150 0x204182 0x204152 (by decide) rfl (by decide) rfl ?_
  rw [show condHolds 4 (StatusFlags.ofRFLAGS t.flags) = true by rw [zf]; rfl]
  simp only [ite_true]
  slot_step ip204182 with [Direct.Form.test8,Direct.Form.legacyByte,breg1]
  refine Cert.jcc ip204184 0x2041c9 0x204186 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  have cl := h.cl
  simp only [StatusFlags.ofRFLAGS_store]
  erw [Direct.PrepParams.test_je]
  simp [cl]

theorem lk_match {t : View} (h : Restored z s f cur a t) (one : z.regs[0] = 1)
    (r15 : t.regs[15] = ctr i) (bp : t.regs[5] = s+176) (st : Stack s) :
    Cert 7 t (fun u => u.pc = 0x2041c9 ∧ u.regs[0] = bump i ∧ KeepsRegs [0,1] t.regs u.regs ∧
      u.ram = memStore t.ram (s+104) (bump i)) := by
  have zf := h.zf
  rw [one] at zf
  have p104 := frame104 s
  apply Cert.atPc h.pc
  refine Cert.jcc ip204150 0x204182 0x204152 (by decide) rfl (by decide) rfl ?_
  rw [show condHolds 4 (StatusFlags.ofRFLAGS t.flags) = false by rw [zf]; rfl]
  simp only [Bool.false_eq_true,ite_false]
  slot_step ip204152 with [r15,ctr_base]
  slot_step ip204159 with [bp,p104]
  · exact st.area.sub 104 8 (by decide)
  slot_step ip20415d with []
  slot_step ip20415f with [Direct.Form.test8,Direct.Form.legacyByte,breg1]
  refine Cert.jcc ip204161 0x204186 0x204163 (by decide) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,
    show ∀ q, condHolds 5 (testSpec q 0#8 0#8) = false from fun _ => rfl,
    Bool.false_eq_true,ite_false]
  refine Cert.jump ip204163 0x2041c9 (by decide) (by decide) rfl (.done ?_)
  refine ⟨rfl,?_,?_,?_⟩
  · simp
  · intro l hl free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]
  · simp

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
