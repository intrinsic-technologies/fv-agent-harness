import Kernel.Proofs.FamilyPathsResolveUser
import Kernel.Proofs.RegistryPCJournalRule

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct Direct.SlotModel.FsRun.Resolve
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open Direct.LoaderBoundary (AvoidCert Avoids)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

macro "jstep " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  slot_avoid_step $site with [SlotModel.Form.storeImm,SlotModel.Form.call,SlotModel.Form.store8X,
    SlotModel.Form.store8,SlotModel.Form.storeImm8,SlotModel.Form.storeImm32,SlotModel.Form.store32X,
    SlotModel.Form.orMem64,Direct.Form.cmpMem8,Direct.Form.imm32X,Direct.Form.subImm8,
    Direct.Form.mulImm32,Direct.Form.shiftCL,Direct.Form.sub_value,Direct.Form.mul_value,
    Direct.Form.jcc32,Direct.Form.jump,Direct.Form.jmp8,Direct.Form.jmp32,Direct.Form.nop,
    Direct.Form.shl64,Direct.Form.or64,Direct.Form.read8,Direct.Form.rom8,Direct.Form.nop2,$facts,*])

theorem middle {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x62a000) :
    Avoids kept (Write.store a v).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp hit
    unfold Window at hp
    rcases hit with role | files
    · have := role_below role
      omega
    · have := file_bounds files
      omega

theorem above_stack {s : Addr} (st : Stack s) {off n : Nat} {v : BitVec n} (h : off + n/8 ≤ 192) :
    Avoids kept (Write.store (s + BitVec.ofNat 64 off) v).journal := by
  have e := stack_off st off (by omega)
  have lo := st.lo
  have hi := st.hi
  exact above (by rw [e]; omega) (by rw [e]; omega)

theorem name_store {a : Addr} (name : NameBuf a) {t n : Nat} {v : BitVec n} (h : t + n/8 ≤ 61) :
    Avoids kept (Write.store (a + BitVec.ofNat 64 t) v).journal := by
  obtain ⟨lo,hi⟩ := name
  have e : (a + BitVec.ofNat 64 t).toNat = a.toNat + t := addr_sum _ _ (by omega)
  exact middle (by rw [e]; omega) (by rw [e]; omega)

theorem name_store0 {a : Addr} (name : NameBuf a) {n : Nat} {v : BitVec n} (h : n/8 ≤ 61) :
    Avoids kept (Write.store a v).journal := by
  obtain ⟨lo,hi⟩ := name
  exact middle (by omega) (by omega)

theorem out_store {a : Addr} {v : BitVec 32} (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + 4 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal :=
  above lo (by omega)

theorem Checked.SlotModel.FsRun.Resolve.seed {x y z : View} {s ret : Addr} {cur : BitVec 32}
    (c : Copied x s ret y) (h : Selected y cur z) (st : Stack s)
    (name : NameBuf x.regs[9]) : Journal.Cert 6 z (Ready x y s cur) := by
  have bx := (h.keep 3 (by decide) (by decide)).trans c.name
  have sp := (h.keep 4 (by decide) (by decide)).trans c.sp
  have bp := (h.keep 5 (by decide) (by decide)).trans c.bp
  have buf := (h.keep 12 (by decide) (by decide)).trans c.buf
  have ino := (h.keep 14 (by decide) (by decide)).trans c.ino
  have dir := (h.keep 15 (by decide) (by decide)).trans c.dir
  have lo := st.lo
  have hi := st.hi
  have n1 := name.1
  have n2 := name.2
  apply AvoidCert.atPc h.pc
  jstep (Mx.mark _ _ ip203f6a rfl Mx.unchanged) with [SlotModel.Form.legacyStoreImm8,bx]
  · exact ⟨by have := name.area.1; omega,name.area.2.1,
      fun p l u => name.area.2.2 p l (by omega)⟩
  · exact name_store0 (v := 0#8) name (by decide)
  jstep (Mx.mark _ _ ip203f6d rfl Mx.unchanged) with [Direct.PrepCert.Form.xor32X]
  jstep (Mx.mark _ _ ip203f70 rfl Mx.unchanged) with [bp,ino,BitVec.add_assoc]
  · exact st.area.sub 112 8 (by decide)
  · exact above (by rw [stack_off st 112 (by omega)]; omega) (by rw [stack_off st 112 (by omega)]; omega)
  jstep (Mx.mark _ _ ip203f74 rfl Mx.unchanged) with [bp,dir,BitVec.add_assoc]
  · exact st.area.sub 120 8 (by decide)
  · exact above (by rw [stack_off st 120 (by omega)]; omega) (by rw [stack_off st 120 (by omega)]; omega)
  jstep (Mx.mark _ _ ip203f78 rfl Mx.unchanged) with [bp,bx,BitVec.add_assoc]
  · exact st.area.sub 88 8 (by decide)
  · exact above (by rw [stack_off st 88 (by omega)]; omega) (by rw [stack_off st 88 (by omega)]; omega)
  refine AvoidCert.jump (Mx.mark _ _ ip203f7c rfl Mx.unchanged) 0x203f99 (by decide) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,?_⟩
  all_goals simp [seeded,bump,bx,sp,bp,buf,ino,dir,h.curReg,h.ram]

theorem Checked.SlotModel.FsRun.Resolve.copy_letter {x y : View} {s : Addr} {cur : BitVec 32}
    {k t : Nat} {m : Ram} {b : BitVec 8} (h : Probe x s cur k t m b 0x204008 y)
    (name : NameBuf x.regs[9]) (fit : t < 60) (hi : k+1 < 256) :
    Journal.Cert 5 y (fun z => z.pc = 0x203ff0 ∧ Collecting x s cur (k+1) (t+1) z ∧
      z.ram = memStore m (x.regs[9]+bump t) b) := by
  apply AvoidCert.atPc h.pc
  jstep (Mx.mark _ _ ip204008 rfl Mx.unchanged) with [h.pos,bump_next]
  jstep (Mx.mark _ _ ip20400b rfl Mx.unchanged) with
    [SlotModel.Form.store8,h.name,h.count,h.dl,h.ram]
  · exact name.area.sub t 1 (by omega)
  · exact name_store name (t := t) (by omega)
  jstep (Mx.mark _ _ ip20400e rfl Mx.unchanged) with [h.count,bump_next]
  jstep (Mx.mark _ _ ip204011 rfl Mx.unchanged) with [bump_next]
  refine AvoidCert.jcc (Mx.mark _ _ ip204018 rfl Mx.unchanged) 0x203ff0 0x20401a (by decide +kernel)
    rfl (by decide) rfl (AvoidCert.done ?_)
  refine ⟨?_,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    exact (bump_branch (limit := 256) (k+1) (by omega) (by decide) _ _).trans
      (ite_eq_right (Nat.ne_of_lt hi))
  all_goals simp [h.sp,h.bp,h.buf,h.name,h.curReg,h.ino,h.dir]

theorem Checked.SlotModel.FsRun.Resolve.end_name {x y : View} {s : Addr} {cur : BitVec 32}
    {k t : Nat} {m : Ram} {b : BitVec 8} (h : Probe x s cur k t m b 0x204030 y)
    (name : NameBuf x.regs[9]) (fit : t ≤ 60) :
    Journal.Cert 3 y (fun z => z.pc = 0x204038 ∧ Cursor x s cur k z ∧
      z.ram = memStore m (x.regs[9]+bump t) 0#8) := by
  have low := SlotInit.move_low (k := t) (by omega)
  apply AvoidCert.atPc h.pc
  jstep (Mx.mark _ _ ip204030 rfl Mx.unchanged) with [h.count,low]
  jstep (Mx.mark _ _ ip204032 rfl Mx.unchanged) with [low]
  jstep (Mx.mark _ _ ip204034 rfl Mx.unchanged) with
    [SlotModel.Form.legacyStoreImm8,h.name,h.ram]
  · exact name.area.sub t 1 (by omega)
  · exact name_store name (t := t) (by omega)
  apply AvoidCert.done
  refine ⟨rfl,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  all_goals simp [h.sp,h.bp,h.buf,h.name,h.curReg,h.pos,h.ino,h.dir]

theorem Checked.SlotModel.FsRun.Resolve.scan_setup {y : View} {s a : Addr} {cur : BitVec 32}
    (pc : y.pc = 0x2040f5) (st : Stack s) (bp : y.regs[5] = s+176)
    (sp : y.regs[4] = s+80) (r8 : y.regs[8] = cur.setWidth 64) (nm : y.regs[3] = a)
    (r10 : y.regs[10] = 1) :
    Journal.Cert 6 y (LHead (setupRam y s cur) s (y.regs[11].setWidth 8) cur a y.regs[12] y.regs[13] 1) := by
  have p104 := frame104 s
  have p128 := frame128 s
  have p135 := frame135 s
  apply AvoidCert.atPc pc
  jstep (Mx.mark _ _ ip2040f5 rfl Mx.unchanged) with []
  jstep (Mx.mark _ _ ip2040fc rfl Mx.unchanged) with []
  jstep (Mx.mark _ _ ip204102 rfl Mx.unchanged) with [bp,p104]
  · exact st.area.sub 104 8 (by decide)
  · exact above_stack st (off := 104) (by decide)
  jstep (Mx.mark _ _ ip204106 rfl Mx.unchanged) with
    [SlotModel.Form.store32X,Direct.Form.store32X,bp,p128,r8,zext32_low]
  · exact st.area.sub 128 4 (by decide)
  · exact above_stack st (off := 128) (by decide)
  jstep (Mx.mark _ _ ip20410a rfl Mx.unchanged) with
    [SlotModel.Form.store8X,Direct.Form.store8X,bp,p135]
  · exact st.area.sub 135 1 (by decide)
  · exact above_stack st (off := 135) (by decide)
  jstep (Mx.mark _ _ ip20410e rfl Mx.unchanged) with []
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [nameField_one]
  · simp
    decide
  · simp [r8]
  · simp [nm]
  · simp [sp]
  · simp [bp]
  · simp [r10]
  · simp
  · simp [setupRam]
    exact Frame.refl _
  · simp
  · simp

theorem Checked.SlotModel.FsRun.Resolve.lk_match {z : View} {i : Nat} {cur : BitVec 32} {s : Addr}
    {f : BitVec 8} {a : Addr} {t : View} (h : Restored z s f cur a t) (one : z.regs[0] = 1)
    (r15 : t.regs[15] = ctr i) (bp : t.regs[5] = s+176) (st : Stack s) :
    Journal.Cert 7 t (fun u => u.pc = 0x2041c9 ∧ u.regs[0] = bump i ∧ KeepsRegs [0,1] t.regs u.regs ∧
      u.ram = memStore t.ram (s+104) (bump i)) := by
  have zf := h.zf
  rw [one] at zf
  have p104 := frame104 s
  apply AvoidCert.atPc h.pc
  refine AvoidCert.jcc (Mx.mark _ _ ip204150 rfl Mx.unchanged) 0x204182 0x204152 (by decide) rfl
    (by decide) rfl ?_
  rw [show condHolds 4 (StatusFlags.ofRFLAGS t.flags) = false by rw [zf]; rfl]
  simp only [Bool.false_eq_true,ite_false]
  jstep (Mx.mark _ _ ip204152 rfl Mx.unchanged) with [r15,ctr_base]
  jstep (Mx.mark _ _ ip204159 rfl Mx.unchanged) with [bp,p104]
  · exact st.area.sub 104 8 (by decide)
  · exact above_stack st (off := 104) (by decide)
  jstep (Mx.mark _ _ ip20415d rfl Mx.unchanged) with []
  jstep (Mx.mark _ _ ip20415f rfl Mx.unchanged) with
    [Direct.Form.test8,Direct.Form.legacyByte,breg1]
  refine AvoidCert.jcc (Mx.mark _ _ ip204161 rfl Mx.unchanged) 0x204186 0x204163 (by decide) rfl
    (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,
    show ∀ q, condHolds 5 (testSpec q 0#8 0#8) = false from fun _ => rfl,
    Bool.false_eq_true,ite_false]
  refine AvoidCert.jump (Mx.mark _ _ ip204163 rfl Mx.unchanged) 0x2041c9 (by decide) (by decide) rfl
    (AvoidCert.done ?_)
  refine ⟨rfl,?_,?_,?_⟩
  · simp
  · intro l hl free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]
  · simp

theorem Checked.SlotModel.FsRun.Resolve.final_out {m0 : Ram} {s a p12 p13 c po pd : Addr}
    {f : BitVec 8} {cur : BitVec 32} {z : View}
    (h : ScanDone m0 s f cur a p12 p13 c po pd z) (fne : f ≠ 0)
    (dirOut : Inside SlotModel.Workspace pd 4) (inoOut : Inside SlotModel.Workspace po 4)
    (dirLo : 0x1220000 ≤ pd.toNat) (dirHi : pd.toNat + 4 ≤ 0x1240000)
    (inoLo : 0x1220000 ≤ po.toNat) (inoHi : po.toNat + 4 ≤ 0x1240000) :
    Journal.Cert 7 z (fun u => u.pc = 0x203f8d ∧ u.regs[10] = 1 ∧ u.regs[0] = 0 ∧
      u.regs[4] = s+80 ∧ u.ram = memStore (memStore z.ram pd cur) po (c.setWidth 32)) := by
  have pc := h.pc
  rw [ite_eq_right fne] at pc
  have dl := h.dl
  apply AvoidCert.atPc pc
  jstep (Mx.mark _ _ ip2041da rfl Mx.unchanged) with [Direct.Form.move32X,h.r8,zext32_low]
  jstep (Mx.mark _ _ ip2041dd rfl Mx.unchanged) with
    [Direct.Form.test8,Direct.Form.legacyByte,breg2]
  refine AvoidCert.jcc (Mx.mark _ _ ip2041df rfl Mx.unchanged) 0x2041f3 0x2041e1 (by decide) rfl
    (by decide) rfl ?_
  rw [show condHolds 5 (StatusFlags.ofRFLAGS ((testSpec _ (z.regs[2].setWidth 8)
      (z.regs[2].setWidth 8)).store z.flags)) = true by
    rw [StatusFlags.ofRFLAGS_store,test_ne,dl]; rfl]
  simp only [ite_true]
  jstep (Mx.mark _ _ ip2041f3 rfl Mx.unchanged) with
    [SlotModel.Form.store32X,Direct.Form.store32X,h.r15,h.r8,zext32_low]
  · exact dirOut
  · exact out_store dirLo dirHi
  jstep (Mx.mark _ _ ip2041f6 rfl Mx.unchanged) with
    [SlotModel.Form.store32X,Direct.Form.store32X,h.r14,h.cx]
  · exact inoOut
  · exact out_store inoLo inoHi
  jstep (Mx.mark _ _ ip2041f9 rfl Mx.unchanged) with []
  refine AvoidCert.jump (Mx.mark _ _ ip2041fb rfl Mx.unchanged) 0x203f8d (by decide) (by decide) rfl
    (AvoidCert.done ?_)
  refine ⟨rfl,?_,by simp,?_,?_⟩
  · simpa using h.r10
  · simpa using h.sp
  · simp

theorem Checked.SlotModel.FsRun.Resolve.path_end {z : View} {v : BitVec 32} {po pd : Addr}
    (pc : z.pc = 0x20421b) (r8 : z.regs[8] = v.setWidth 64) (hv : v.toNat < 256)
    (name : NameBuf z.regs[3]) (r14 : z.regs[14] = po) (r15 : z.regs[15] = pd)
    (dirOut : Inside SlotModel.Workspace pd 4) (inoOut : Inside SlotModel.Workspace po 4)
    (dirLo : 0x1220000 ≤ pd.toNat) (dirHi : pd.toNat + 4 ≤ 0x1240000)
    (inoLo : 0x1220000 ≤ po.toNat) (inoHi : po.toNat + 4 ≤ 0x1240000) :
    Journal.Cert 8 z (fun u => u.pc = 0x20423f ∧ u.regs[0] = 0 ∧ u.regs[4] = z.regs[4] ∧
      u.ram = memStore (memStore (memStore z.ram pd (inoParent z.ram v.toNat)) po v)
        z.regs[3] 0#8) := by
  have area := SlotModel.FsRecovery.Inode.inode hv
  apply AvoidCert.atPc pc
  jstep (Mx.mark _ _ ip20421b rfl Mx.unchanged) with [Direct.Form.move32X,r8,zext32_low]
  jstep (Mx.mark _ _ ip20421e rfl Mx.unchanged) with [scaleV hv]
  jstep (Mx.mark _ _ ip204225 rfl Mx.unchanged) with [parentEa]
  · exact (area.sub 24 4 (by decide)).mono fun _ => SlotModel.Workspace.input
  jstep (Mx.mark _ _ ip20422b rfl Mx.unchanged) with
    [SlotModel.Form.store32X,Direct.Form.store32X,r15]
  · exact dirOut
  · exact out_store dirLo dirHi
  jstep (Mx.mark _ _ ip20422e rfl Mx.unchanged) with
    [SlotModel.Form.store32X,Direct.Form.store32X,r14,r8,zext32_low]
  · exact inoOut
  · exact out_store inoLo inoHi
  jstep (Mx.mark _ _ ip204231 rfl Mx.unchanged) with [SlotModel.Form.legacyStoreImm8]
  · have g : Inside SlotModel.Workspace z.regs[3] 1 := ⟨by have := name.area.1; omega,name.area.2.1,
      fun p l u => name.area.2.2 p l (by omega)⟩
    simpa [View.ea,View.reg,Disp.value] using g
  · simpa [View.ea,View.reg,Disp.value] using name_store0 name (n := 8) (v := 0#8) (by decide)
  jstep (Mx.mark _ _ ip204234 rfl Mx.unchanged) with []
  refine AvoidCert.jump (Mx.mark _ _ ip204236 rfl Mx.unchanged) 0x20423f (by decide) (by decide) rfl
    (AvoidCert.done ?_)
  refine ⟨rfl,by simp,by simp,?_⟩
  simp [inoParent]

theorem Checked.SlotModel.FsRun.Resolve.final_dot {z : View} {v : BitVec 32} {s po pd : Addr}
    (pc : z.pc = 0x2041da) (dl0 : z.regs[2].setWidth 8 = 0)
    (cx : z.regs[1].setWidth 32 = v) (hv : v.toNat < 256) (name : NameBuf z.regs[3])
    (r14 : z.regs[14] = po) (r15 : z.regs[15] = pd) (r10 : z.regs[10] = 1)
    (sp : z.regs[4] = s+80)
    (dirOut : Inside SlotModel.Workspace pd 4) (inoOut : Inside SlotModel.Workspace po 4)
    (dirLo : 0x1220000 ≤ pd.toNat) (dirHi : pd.toNat + 4 ≤ 0x1240000)
    (inoLo : 0x1220000 ≤ po.toNat) (inoHi : po.toNat + 4 ≤ 0x1240000) :
    Journal.Cert 11 z (fun u => u.pc = 0x203f8d ∧ u.regs[10] = 1 ∧ u.regs[0] = 0 ∧ u.regs[4] = s+80 ∧
      u.ram = memStore (memStore (memStore z.ram z.regs[3] 0#8) pd
        (inoParent (memStore z.ram z.regs[3] 0#8) v.toNat)) po v) := by
  have area := SlotModel.FsRecovery.Inode.inode hv
  have dl0' : BitVec.setWidth 8 z.regs[2] = 0#8 := dl0
  apply AvoidCert.atPc pc
  jstep (Mx.mark _ _ ip2041da rfl Mx.unchanged) with [Direct.Form.move32X]
  jstep (Mx.mark _ _ ip2041dd rfl Mx.unchanged) with
    [Direct.Form.test8,Direct.Form.legacyByte,breg2]
  refine AvoidCert.jcc (Mx.mark _ _ ip2041df rfl Mx.unchanged) 0x2041f3 0x2041e1 (by decide) rfl
    (by decide) rfl ?_
  rw [show condHolds 5 (StatusFlags.ofRFLAGS ((testSpec _ (z.regs[2].setWidth 8)
      (z.regs[2].setWidth 8)).store z.flags)) = false by
    rw [StatusFlags.ofRFLAGS_store,test_ne,dl0']; rfl]
  simp only [Bool.false_eq_true,ite_false]
  jstep (Mx.mark _ _ ip2041e1 rfl Mx.unchanged) with [SlotModel.Form.legacyStoreImm8]
  · have g : Inside SlotModel.Workspace z.regs[3] 1 := ⟨by have := name.area.1; omega,name.area.2.1,
      fun p l u => name.area.2.2 p l (by omega)⟩
    simpa [View.ea,View.reg,Disp.value] using g
  · simpa [View.ea,View.reg,Disp.value] using name_store0 name (n := 8) (v := 0#8) (by decide)
  jstep (Mx.mark _ _ ip2041e4 rfl Mx.unchanged) with [Direct.Form.move32,cx]
  jstep (Mx.mark _ _ ip2041e6 rfl Mx.unchanged) with []
  jstep (Mx.mark _ _ ip2041ed rfl Mx.unchanged) with [scaleV hv,parentEa]
  · exact (area.sub 24 4 (by decide)).mono fun _ => SlotModel.Workspace.input
  jstep (Mx.mark _ _ ip2041f3 rfl Mx.unchanged) with
    [SlotModel.Form.store32X,Direct.Form.store32X,r15]
  · exact dirOut
  · exact out_store dirLo dirHi
  jstep (Mx.mark _ _ ip2041f6 rfl Mx.unchanged) with
    [SlotModel.Form.store32X,Direct.Form.store32X,r14,cx]
  · exact inoOut
  · exact out_store inoLo inoHi
  jstep (Mx.mark _ _ ip2041f9 rfl Mx.unchanged) with []
  refine AvoidCert.jump (Mx.mark _ _ ip2041fb rfl Mx.unchanged) 0x203f8d (by decide) (by decide) rfl
    (AvoidCert.done ?_)
  refine ⟨rfl,?_,by simp,?_,?_⟩
  · simpa using r10
  · simpa using sp
  · simp [inoParent]

registry_journal SlotModel.FsRun.Resolve.ks_loop

theorem jk_enter {x : View} (pc : x.pc = 0x207020) (stack : Inside SlotModel.Workspace (x.regs[4]-8) 8)
    (lo : 0x1220000 ≤ (x.regs[4]-8).toNat) (hi : (x.regs[4]-8).toNat + 8 ≤ 0x1240000) :
    Journal.Cert 5 x (KLoop x 0) := by
  apply AvoidCert.atPc pc
  jstep (Mx.mark _ _ ip207020 rfl Mx.unchanged) with []
  · exact stack
  · exact above lo (by omega)
  jstep (Mx.mark _ _ ip207021 rfl Mx.unchanged) with []
  jstep (Mx.mark _ _ ip207024 rfl Mx.unchanged) with []
  jstep (Mx.mark _ _ ip207026 rfl Mx.unchanged) with []
  jstep (Mx.mark _ _ ip207028 rfl Mx.unchanged) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp [bump],by simp,by simp,by simp,?_,rfl⟩
  intro l hl free
  simp at free
  simp (disch := omega)

theorem jkstreq {x : View} {ret : Addr} {c : Nat} (pc : x.pc = 0x207020) (f : KFrame x ret)
    (lo : 0x1220000 ≤ (x.regs[4]-8).toNat) (hi : (x.regs[4]-8).toNat + 8 ≤ 0x1240000)
    (rd : Readable64 x.regs[7] x.regs[6])
    (hc : ksCost (SlotModel.SysTransition.pushed x) x.regs[7] x.regs[6] 64 0 = c) {v : Addr}
    (hv : ksRes (SlotModel.SysTransition.pushed x) x.regs[7] x.regs[6] 64 0 = v) :
    Journal.Cert (c + 5) x (KDone x ret v) := by
  rw [Nat.add_comm]
  exact hv ▸ hc ▸ ((jk_enter pc f.push lo hi).bind fun _ h =>
    Checked.SlotModel.FsRun.Resolve.ks_loop f rd 64 0 (by omega) (by omega) h)

theorem Checked.SlotModel.FsRun.Resolve.lk_call {y : View} {i : Nat} (pc : y.pc = 0x204126) (cs : CallStack y.regs[4])
    (r14 : y.regs[14] = nameField i) (rd : Readable64 (nameField i) y.regs[3])
    (low : ∀ k, k < 64 → (nameField i + bump k).toNat < 0x62a000 ∧
      (y.regs[3] + bump k).toNat < 0x62a000) :
    Journal.Cert (ksCost y.ram (nameField i) y.regs[3] 64 0 + 9) y (fun z => z.pc = 0x204134 ∧
      z.regs[0] = ksRes y.ram (nameField i) y.regs[3] 64 0 ∧ z.regs[4] = y.regs[4] ∧ z.regs[5] = y.regs[5] ∧
      z.regs[3] = y.regs[9] ∧ KeepsRegs [0,1,2,3,4,5,6,7] y.regs z.regs ∧
      z.ram = memStore (memStore y.ram (y.regs[4]-8) (0x204134 : Addr)) (y.regs[4]-8-8) y.regs[5]) := by
  apply AvoidCert.atPc pc
  jstep (Mx.mark _ _ ip204126 rfl Mx.unchanged) with [r14]
  jstep (Mx.mark _ _ ip204129 rfl Mx.unchanged) with []
  jstep (Mx.mark _ _ ip20412c rfl Mx.unchanged) with []
  jstep (Mx.mark _ _ ip20412f rfl Mx.unchanged) with []
  · exact cs.ret
  · exact above cs.hiRet.1 (by have := cs.hiRet.2; omega)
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
  refine (jkstreq (ret := 0x204134) (v := ksRes y.ram (nameField i) y.regs[3] 64 0) rfl
    ⟨?_,?_,?_,?_,?_,by decide⟩ ?_ ?_ ?_ ?_ ?_).weaken fun z d => ?_
  · simpa using cs.push
  · simpa using cs.pushIn
  · simpa using cs.retIn
  · simpa using cs.apart
  · simpa using read_back (y.ram) (y.regs[4]-8) (0x204134 : Addr) (by decide) (by decide)
  · simpa using cs.hiPush.1
  · simpa using cs.hiPush.2
  · simpa using rd
  · symm
    simp [SlotModel.SysTransition.pushed]
    exact ksCost_congr agree 64 0 (by omega)
  · symm
    simp [SlotModel.SysTransition.pushed]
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
      simp [SlotModel.SysTransition.pushed]

registry_journal SlotModel.FsRun.Resolve.Copied.resolve

end Kernel.Proofs.Registry.PC.Journal
