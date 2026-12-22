import Kernel.Proofs.FamilyPathsResolveLookup

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

attribute [local irreducible] ksCost ksRes

def Outside (s p : Addr) : Prop := ¬ Window (s.toNat+64) 16 p

structure LHead (m0 : Ram) (s : Addr) (f : BitVec 8) (cur : BitVec 32) (a p12 p13 : Addr) (i : Nat)
    (y : View) : Prop where
  pc : y.pc = 0x204110
  r14 : y.regs[14] = nameField i
  r15 : y.regs[15] = ctr i
  r8 : y.regs[8] = cur.setWidth 64
  name : y.regs[3] = a
  sp : y.regs[4] = s+80
  bp : y.regs[5] = s+176
  r10 : y.regs[10] = 1
  r11 : y.regs[11].setWidth 8 = f
  frame : Frame (Outside s) m0 y.ram
  r12 : y.regs[12] = p12
  r13 : y.regs[13] = p13

structure LEnd (m0 : Ram) (s : Addr) (f : BitVec 8) (cur : BitVec 32) (a p12 p13 : Addr) (z : View) :
    Prop where
  pc : z.pc = 0x204196
  dl : z.regs[2].setWidth 8 = 1
  r8 : z.regs[8] = cur.setWidth 64
  name : z.regs[3] = a
  sp : z.regs[4] = s+80
  bp : z.regs[5] = s+176
  r10 : z.regs[10] = 1
  r11 : z.regs[11].setWidth 8 = f
  frame : Frame (Outside s) m0 z.ram
  r12 : z.regs[12] = p12
  r13 : z.regs[13] = p13

def Cand (m0 : Ram) (cur : BitVec 32) (i : Nat) : Prop :=
  inoId m0 i ≠ 0 ∧ inoNlink m0 i ≠ 0 ∧ inoParent m0 i = cur

variable {m0 : Ram} {s : Addr} {f : BitVec 8} {cur : BitVec 32} {a p12 p13 : Addr} {i : Nat}
  {x y z : View}

theorem outside_low (st : Stack s) {q : Addr} {n : Nat} (lo : 0x100000 ≤ q.toNat)
    (hq : q.toNat + n ≤ 0x1220000) : Inside (Outside s) q n :=
  ⟨by omega,lo,fun p l u => by unfold Outside Window; have := st.lo; omega⟩

theorem head_id (h : Frame (Outside s) m0 y.ram) (st : Stack s) (hi : i < 256) :
    inoId y.ram i = inoId m0 i := by
  have b := inodeAddr_bounds hi
  exact h.load (n := 64) (outside_low st (by omega) (by omega))

theorem head_nlink (h : Frame (Outside s) m0 y.ram) (st : Stack s) (hi : i < 256) :
    inoNlink y.ram i = inoNlink m0 i := by
  have b := inodeAddr_bounds hi
  have e : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  exact h.load (n := 32) (outside_low st (by omega) (by omega))

theorem head_parent (h : Frame (Outside s) m0 y.ram) (st : Stack s) (hi : i < 256) :
    inoParent y.ram i = inoParent m0 i := by
  have b := inodeAddr_bounds hi
  have e : (inodeAddr i + 24).toNat = (inodeAddr i).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  exact h.load (n := 32) (outside_low st (by omega) (by omega))

def Next (m0 : Ram) (s : Addr) (f : BitVec 8) (cur : BitVec 32) (a p12 p13 : Addr) (i : Nat) (z : View) :
    Prop :=
  if i+1 = 256 then LEnd m0 s f cur a p12 p13 z else LHead m0 s f cur a p12 p13 (i+1) z

def skipCost (m0 : Ram) (i : Nat) : Nat :=
  if inoId m0 i = 0 then 9 else if inoNlink m0 i = 0 then 11 else 13

theorem skip_finish (h : LHead m0 s f cur a p12 p13 i y)
    (keep : KeepsRegs [1,2,14,15] y.regs z.regs) (dl : z.regs[2].setWidth 8 = 1) (zram : z.ram = y.ram)
    (pc : z.pc = if i+1 = 256 then 0x204196 else 0x204110)
    (r14 : z.regs[14] = nameField (i+1)) (r15 : z.regs[15] = ctr (i+1)) :
    Next m0 s f cur a p12 p13 i z := by
  have r8 : z.regs[8] = cur.setWidth 64 := (keep 8 (by decide) (by decide)).trans h.r8
  have nm : z.regs[3] = a := (keep 3 (by decide) (by decide)).trans h.name
  have sp : z.regs[4] = s+80 := (keep 4 (by decide) (by decide)).trans h.sp
  have bp : z.regs[5] = s+176 := (keep 5 (by decide) (by decide)).trans h.bp
  have r10 : z.regs[10] = 1 := (keep 10 (by decide) (by decide)).trans h.r10
  have r11 : z.regs[11].setWidth 8 = f := by rw [keep 11 (by decide) (by decide)]; exact h.r11
  have fr : Frame (Outside s) m0 z.ram := by rw [zram]; exact h.frame
  have q12 : z.regs[12] = p12 := (keep 12 (by decide) (by decide)).trans h.r12
  have q13 : z.regs[13] = p13 := (keep 13 (by decide) (by decide)).trans h.r13
  unfold Next
  by_cases e : i+1 = 256
  · rw [ite_eq_left e]
    rw [ite_eq_left e] at pc
    exact ⟨pc,dl,r8,nm,sp,bp,r10,r11,fr,q12,q13⟩
  · rw [ite_eq_right e]
    rw [ite_eq_right e] at pc
    exact ⟨pc,r14,r15,r8,nm,sp,bp,r10,r11,fr,q12,q13⟩

theorem skip_round (h : LHead m0 s f cur a p12 p13 i y) (st : Stack s) (hi : i < 256)
    (nc : ¬ Cand m0 cur i) : Cert (skipCost m0 i) y (Next m0 s f cur a p12 p13 i) := by
  have hid := head_id h.frame st hi
  have hnl := head_nlink h.frame st hi
  have hpa := head_parent h.frame st hi
  by_cases d0 : inoId m0 i = 0
  · rw [show skipCost m0 i = 3 + (3 + 3) by rw [skipCost,ite_eq_left d0]]
    refine (lk_id hi h.pc h.r14).bind fun z c => ?_
    obtain ⟨zpc,zdl,zkeep,zram⟩ := c
    rw [hid,ite_eq_left d0] at zpc
    refine (lk_skip zpc).bind fun t c2 => ?_
    obtain ⟨tpc,tkeep,tram⟩ := c2
    have t14 : t.regs[14] = nameField i := by
      rw [tkeep 14 (by decide) (by decide),zkeep 14 (by decide) (by decide),h.r14]
    have t15 : t.regs[15] = ctr i := by
      rw [tkeep 15 (by decide) (by decide),zkeep 15 (by decide) (by decide),h.r15]
    refine (lk_advance tpc t14 t15 hi).weaken fun u c3 => ?_
    obtain ⟨upc,u14,u15,ukeep,uram⟩ := c3
    refine skip_finish h (fun l hl free => ?_)
      (by rw [ukeep 2 (by decide) (by decide),tkeep 2 (by decide) (by decide)]; exact zdl)
      (by rw [uram,tram,zram]) upc u14 u15
    simp at free
    rw [ukeep l hl (by simp; omega),tkeep l hl (by simp; omega),zkeep l hl (by simp; omega)]
  by_cases d1 : inoNlink m0 i = 0
  · rw [show skipCost m0 i = 3 + (2 + (3 + 3)) by rw [skipCost,ite_eq_right d0,ite_eq_left d1]]
    refine (lk_id hi h.pc h.r14).bind fun z c => ?_
    obtain ⟨zpc,zdl,zkeep,zram⟩ := c
    rw [hid,ite_eq_right d0] at zpc
    have z14 : z.regs[14] = nameField i := by rw [zkeep 14 (by decide) (by decide),h.r14]
    refine (lk_nlink hi zpc z14).bind fun t c2 => ?_
    obtain ⟨tpc,tregs,tram⟩ := c2
    rw [zram,hnl,ite_eq_left d1] at tpc
    refine (lk_unlinked tpc).bind fun v c3 => ?_
    obtain ⟨vpc,vkeep,vram⟩ := c3
    have v14 : v.regs[14] = nameField i := by
      rw [vkeep 14 (by decide) (by decide),tregs,z14]
    have v15 : v.regs[15] = ctr i := by
      rw [vkeep 15 (by decide) (by decide),tregs,zkeep 15 (by decide) (by decide),h.r15]
    refine (lk_advance vpc v14 v15 hi).weaken fun u c4 => ?_
    obtain ⟨upc,u14,u15,ukeep,uram⟩ := c4
    refine skip_finish h (fun l hl free => ?_)
      (by rw [ukeep 2 (by decide) (by decide),vkeep 2 (by decide) (by decide),tregs]; exact zdl)
      (by rw [uram,vram,tram,zram]) upc u14 u15
    simp at free
    rw [ukeep l hl (by simp; omega),vkeep l hl (by simp; omega),tregs,zkeep l hl (by simp; omega)]
  have d2 : inoParent m0 i ≠ cur := fun e => nc ⟨d0,d1,e⟩
  rw [show skipCost m0 i = 3 + (2 + (2 + (3 + 3))) by rw [skipCost,ite_eq_right d0,ite_eq_right d1]]
  refine (lk_id hi h.pc h.r14).bind fun z c => ?_
  obtain ⟨zpc,zdl,zkeep,zram⟩ := c
  rw [hid,ite_eq_right d0] at zpc
  have z14 : z.regs[14] = nameField i := by rw [zkeep 14 (by decide) (by decide),h.r14]
  have z8 : z.regs[8] = cur.setWidth 64 := by rw [zkeep 8 (by decide) (by decide),h.r8]
  refine (lk_nlink hi zpc z14).bind fun t c2 => ?_
  obtain ⟨tpc,tregs,tram⟩ := c2
  rw [zram,hnl,ite_eq_right d1] at tpc
  refine (lk_parent hi tpc (by rw [tregs]; exact z14) (by rw [tregs]; exact z8)).bind fun v c3 => ?_
  obtain ⟨vpc,vregs,vram⟩ := c3
  rw [tram,zram,hpa,ite_eq_right d2] at vpc
  refine (lk_skip vpc).bind fun w c4 => ?_
  obtain ⟨wpc,wkeep,wram⟩ := c4
  have w14 : w.regs[14] = nameField i := by
    rw [wkeep 14 (by decide) (by decide),vregs,tregs,z14]
  have w15 : w.regs[15] = ctr i := by
    rw [wkeep 15 (by decide) (by decide),vregs,tregs,zkeep 15 (by decide) (by decide),h.r15]
  refine (lk_advance wpc w14 w15 hi).weaken fun u c5 => ?_
  obtain ⟨upc,u14,u15,ukeep,uram⟩ := c5
  refine skip_finish h (fun l hl free => ?_)
    (by rw [ukeep 2 (by decide) (by decide),wkeep 2 (by decide) (by decide),vregs,tregs]; exact zdl)
    (by rw [uram,wram,vram,tram,zram]) upc u14 u15
  simp at free
  rw [ukeep l hl (by simp; omega),wkeep l hl (by simp; omega),vregs,tregs,
    zkeep l hl (by simp; omega)]

theorem ksRes_val (m : Ram) (a b : Addr) :
    ∀ fuel k, ksRes m a b fuel k = 0 ∨ ksRes m a b fuel k = 1 := by
  intro fuel
  induction fuel with
  | zero => intro k; left; simp [ksRes]
  | succ fuel ih =>
    intro k
    rw [ksRes]
    split
    · exact .inl rfl
    split
    · exact .inr rfl
    split
    · exact .inl rfl
    exact ih (k+1)

structure LFound (m0 : Ram) (s : Addr) (f : BitVec 8) (cur : BitVec 32) (a p12 p13 : Addr) (i : Nat)
    (z : View) : Prop where
  pc : z.pc = 0x2041c9
  dl : z.regs[2].setWidth 8 = 1
  r8 : z.regs[8] = cur.setWidth 64
  name : z.regs[3] = a
  sp : z.regs[4] = s+80
  bp : z.regs[5] = s+176
  r10 : z.regs[10] = 1
  r11 : z.regs[11].setWidth 8 = f
  save : memLoad z.ram (s+104) 64 = bump i
  frame : Frame (fun p => Outside s p ∧ ¬ Window (s.toNat+104) 8 p) m0 z.ram
  cand : Cand m0 cur i
  r12 : z.regs[12] = p12
  r13 : z.regs[13] = p13

theorem stack_off (st : Stack s) (off : Nat) (h : off ≤ 192) :
    (s + BitVec.ofNat 64 off).toNat = s.toNat + off :=
  addr_sum _ _ (by have := st.hi; omega)

theorem stack_out (st : Stack s) {off n : Nat} (h1 : 80 ≤ off) (h2 : off + n ≤ 192) :
    Inside (Outside s) (s + BitVec.ofNat 64 off) n := by
  have e := stack_off st off (by omega)
  have := st.lo
  have := st.hi
  exact ⟨by omega,by omega,fun p l u => by unfold Outside Window; omega⟩

theorem call_frame (st : Stack s) (m : Ram) (v w : Addr) :
    Frame (Outside s) m (memStore (memStore m (s+80-8) v) (s+80-8-8) w) := by
  have e1 : s + 80 - 8 = s + BitVec.ofNat 64 72 := by bv_omega
  have e2 : s + BitVec.ofNat 64 72 - 8 = s + BitVec.ofNat 64 64 := by bv_omega
  have n1 := stack_off st 72 (by omega)
  have n2 := stack_off st 64 (by omega)
  rw [e1,e2]
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) ?_ ?_) ?_ ?_
  · rw [n1]; have := st.hi; omega
  · intro p hp lo hi
    apply hp
    unfold Window
    rw [n1] at lo hi
    omega
  · rw [n2]; have := st.hi; omega
  · intro p hp lo hi
    apply hp
    unfold Window
    rw [n2] at lo hi
    omega

theorem next_of {i : Nat} (pc : z.pc = if i+1 = 256 then 0x204196 else 0x204110)
    (r14 : z.regs[14] = nameField (i+1)) (r15 : z.regs[15] = ctr (i+1))
    (r8 : z.regs[8] = cur.setWidth 64) (nm : z.regs[3] = a) (sp : z.regs[4] = s+80)
    (bp : z.regs[5] = s+176) (r10 : z.regs[10] = 1) (r11 : z.regs[11].setWidth 8 = f)
    (dl : z.regs[2].setWidth 8 = 1) (q12 : z.regs[12] = p12) (q13 : z.regs[13] = p13)
    (fr : Frame (Outside s) m0 z.ram) : Next m0 s f cur a p12 p13 i z := by
  unfold Next
  by_cases e : i+1 = 256
  · rw [ite_eq_left e]
    rw [ite_eq_left e] at pc
    exact ⟨pc,dl,r8,nm,sp,bp,r10,r11,fr,q12,q13⟩
  · rw [ite_eq_right e]
    rw [ite_eq_right e] at pc
    exact ⟨pc,r14,r15,r8,nm,sp,bp,r10,r11,fr,q12,q13⟩

def candCost (m0 : Ram) (a : Addr) (i : Nat) : Nat :=
  ksCost m0 (nameField i) a 64 0 + (if ksRes m0 (nameField i) a 64 0 = 0 then 30 else 31)

theorem cand_round (h : LHead m0 s f cur a p12 p13 i y) (st : Stack s) (hi : i < 256)
    (c : Cand m0 cur i) (cs : CallStack (s+80)) (rd : Readable64 (nameField i) a)
    (low : ∀ k, k < 64 → 0x100000 ≤ (nameField i + bump k).toNat ∧
      (nameField i + bump k).toNat < 0x62a000 ∧
      0x100000 ≤ (a + bump k).toNat ∧ (a + bump k).toNat < 0x62a000)
    (fl : memLoad m0 (s+135) 8 = f) (cw : memLoad m0 (s+128) 32 = cur)
    (nm : memLoad m0 (s+88) 64 = a) :
    Cert (candCost m0 a i) y (fun z =>
      (ksRes m0 (nameField i) a 64 0 = 0 ∧ Next m0 s f cur a p12 p13 i z) ∨
      (ksRes m0 (nameField i) a 64 0 = 1 ∧ LFound m0 s f cur a p12 p13 i z)) := by
  have hid := head_id h.frame st hi
  have hnl := head_nlink h.frame st hi
  have hpa := head_parent h.frame st hi
  obtain ⟨c0,c1,c2⟩ := c
  have agree : ∀ k, k < 64 → byteA y.ram (nameField i) k = byteA m0 (nameField i) k ∧
      byteA y.ram a k = byteA m0 a k := by
    intro k hk
    obtain ⟨l0,l1,l2,l3⟩ := low k hk
    exact ⟨h.frame.load (n := 8) (outside_low st l0 (by omega)),
      h.frame.load (n := 8) (outside_low st l2 (by omega))⟩
  have kc := ksCost_congr agree 64 0 (by omega)
  have kr := ksRes_congr agree 64 0 (by omega)
  have val := ksRes_val m0 (nameField i) a 64 0
  have p1 : ∀ {z : View}, (z.pc = if inoId y.ram i = 0 then 0x204170 else 0x204119) →
      z.pc = 0x204119 := fun e => by rw [e,hid,ite_eq_right c0]
  unfold candCost
  rw [← kc,← kr]
  rw [show ksCost y.ram (nameField i) a 64 0 + (if ksRes y.ram (nameField i) a 64 0 = 0 then 30 else 31) =
      3 + (2 + (2 + ((ksCost y.ram (nameField i) a 64 0 + 9) +
        (8 + (if ksRes y.ram (nameField i) a 64 0 = 0 then 3 + 3 else 7))))) by split <;> omega]
  refine (lk_id hi h.pc h.r14).bind fun z1 d1 => ?_
  obtain ⟨z1pc,_,z1keep,z1ram⟩ := d1
  have z14 : z1.regs[14] = nameField i := by rw [z1keep 14 (by decide) (by decide),h.r14]
  refine (lk_nlink hi (p1 z1pc) z14).bind fun z2 d2 => ?_
  obtain ⟨z2pc,z2regs,z2ram⟩ := d2
  rw [z1ram,hnl,ite_eq_right c1] at z2pc
  have z8 : z1.regs[8] = cur.setWidth 64 := by rw [z1keep 8 (by decide) (by decide),h.r8]
  refine (lk_parent hi z2pc (by rw [z2regs]; exact z14) (by rw [z2regs]; exact z8)).bind
    fun z3 d3 => ?_
  obtain ⟨z3pc,z3regs,z3ram⟩ := d3
  rw [z2ram,z1ram,hpa,ite_eq_left c2] at z3pc
  have z3k : ∀ l (hl : l < 32), l ∉ [2] → z3.regs[l] = y.regs[l] := fun l hl free => by
    rw [z3regs,z2regs,z1keep l hl free]
  have z3sp : z3.regs[4] = s+80 := (z3k 4 (by decide) (by decide)).trans h.sp
  have z3a : z3.regs[3] = a := (z3k 3 (by decide) (by decide)).trans h.name
  have z3bp : z3.regs[5] = s+176 := (z3k 5 (by decide) (by decide)).trans h.bp
  have z3r : z3.ram = y.ram := by rw [z3ram,z2ram,z1ram]
  have cs3 : CallStack z3.regs[4] := by rw [z3sp]; exact cs
  have call := lk_call z3pc cs3 (by rw [z3regs,z2regs]; exact z14) (by rw [z3a]; exact rd)
    (fun k hk => by rw [z3a]; exact ⟨(low k hk).2.1,(low k hk).2.2.2⟩)
  rw [z3r,z3a] at call
  refine call.bind fun z4 d4 => ?_
  obtain ⟨z4pc,z4ax,z4sp,z4bp,_,z4keep,z4ram⟩ := d4
  rw [z3sp,z3bp] at z4ram
  have fr4 : Frame (Outside s) m0 z4.ram := by
    rw [z4ram]; exact h.frame.trans (call_frame st _ _ _)
  have fl4 : memLoad z4.ram (s+135) 8 = f :=
    (fr4.load (n := 8) (stack_out st (off := 135) (by omega) (by omega))).trans fl
  have cw4 : memLoad z4.ram (s+128) 32 = cur :=
    (fr4.load (n := 32) (stack_out st (off := 128) (by omega) (by omega))).trans cw
  have nm4 : memLoad z4.ram (s+88) 64 = a :=
    (fr4.load (n := 64) (stack_out st (off := 88) (by omega) (by omega))).trans nm
  refine (lk_restore z4pc st (by rw [z4bp,z3bp]) fl4 cw4 nm4).bind fun t dt => ?_
  have t14 : t.regs[14] = nameField i := by
    rw [dt.keep 14 (by decide) (by decide),z4keep 14 (by decide) (by decide),
      z3regs,z2regs]; exact z14
  have t15 : t.regs[15] = ctr i := by
    rw [dt.keep 15 (by decide) (by decide),z4keep 15 (by decide) (by decide),
      z3k 15 (by decide) (by decide),h.r15]
  have tsp : t.regs[4] = s+80 := by
    rw [dt.keep 4 (by decide) (by decide),z4sp,z3sp]
  have tbp : t.regs[5] = s+176 := by
    rw [dt.keep 5 (by decide) (by decide),z4bp,z3bp]
  have tr11 : t.regs[11].setWidth 8 = f := by rw [dt.flag]; exact low8 f
  have frt : Frame (Outside s) m0 t.ram := by rw [dt.ram]; exact fr4
  rcases val with r0 | r1
  · rw [← kr] at r0
    rw [ite_eq_left r0]
    have zero : z4.regs[0] = 0 := by rw [z4ax,r0]
    refine (lk_nomatch dt zero).bind fun u du => ?_
    obtain ⟨upc,uregs,uram⟩ := du
    refine (lk_advance upc (by rw [uregs]; exact t14) (by rw [uregs]; exact t15) hi).weaken
      fun v dv => ?_
    obtain ⟨vpc,v14,v15,vkeep,vram⟩ := dv
    refine .inl ⟨r0,next_of vpc v14 v15 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · rw [vkeep 8 (by decide) (by decide),uregs]; exact dt.cur
    · rw [vkeep 3 (by decide) (by decide),uregs]; exact dt.name
    · rw [vkeep 4 (by decide) (by decide),uregs]; exact tsp
    · rw [vkeep 5 (by decide) (by decide),uregs]; exact tbp
    · rw [vkeep 10 (by decide) (by decide),uregs]; exact dt.r10
    · rw [vkeep 11 (by decide) (by decide),uregs]; exact tr11
    · rw [vkeep 2 (by decide) (by decide),uregs]; exact dt.dl
    · rw [vkeep 12 (by decide) (by decide),uregs,dt.keep 12 (by decide) (by decide),
        z4keep 12 (by decide) (by decide),z3k 12 (by decide) (by decide)]; exact h.r12
    · rw [vkeep 13 (by decide) (by decide),uregs,dt.keep 13 (by decide) (by decide),
        z4keep 13 (by decide) (by decide),z3k 13 (by decide) (by decide)]; exact h.r13
    · rw [vram,uram]; exact frt
  · rw [← kr] at r1
    rw [ite_eq_right (by rw [r1]; decide)]
    have one : z4.regs[0] = 1 := by rw [z4ax,r1]
    refine (lk_match dt one t15 tbp st).weaken fun u du => ?_
    obtain ⟨upc,uax,ukeep,uram⟩ := du
    refine .inr ⟨r1,upc,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨c0,c1,c2⟩,?_,?_⟩
    · rw [ukeep 2 (by decide) (by decide)]; exact dt.dl
    · rw [ukeep 8 (by decide) (by decide)]; exact dt.cur
    · rw [ukeep 3 (by decide) (by decide)]; exact dt.name
    · rw [ukeep 4 (by decide) (by decide)]; exact tsp
    · rw [ukeep 5 (by decide) (by decide)]; exact tbp
    · rw [ukeep 10 (by decide) (by decide)]; exact dt.r10
    · rw [ukeep 11 (by decide) (by decide)]; exact tr11
    · rw [uram]
      exact read_back _ _ _ (by decide) (by decide)
    · rw [uram]
      have n104 := stack_off st 104 (by omega)
      refine Frame.afterWrite _ _ _ (frt.mono fun _ hp => hp.1) ?_ ?_
      · have : (s + 104 : Addr).toNat = s.toNat + 104 := n104
        rw [this]; have := st.hi; omega
      · intro p hp lo hi'
        apply hp.2
        have : (s + 104 : Addr).toNat = s.toNat + 104 := n104
        rw [this] at lo hi'
        unfold Window
        omega
    · rw [ukeep 12 (by decide) (by decide),dt.keep 12 (by decide) (by decide),
        z4keep 12 (by decide) (by decide),z3k 12 (by decide) (by decide)]; exact h.r12
    · rw [ukeep 13 (by decide) (by decide),dt.keep 13 (by decide) (by decide),
        z4keep 13 (by decide) (by decide),z3k 13 (by decide) (by decide)]; exact h.r13

instance (m0 : Ram) (cur : BitVec 32) (i : Nat) : Decidable (Cand m0 cur i) := by
  unfold Cand; infer_instance

def Matched (m0 : Ram) (cur : BitVec 32) (a : Addr) (i : Nat) : Prop :=
  Cand m0 cur i ∧ ksRes m0 (nameField i) a 64 0 = 1

instance (m0 : Ram) (cur : BitVec 32) (a : Addr) (i : Nat) : Decidable (Matched m0 cur a i) := by
  unfold Matched; infer_instance

def roundCost (m0 : Ram) (cur : BitVec 32) (a : Addr) (i : Nat) : Nat :=
  if Cand m0 cur i then candCost m0 a i else skipCost m0 i

def scanCost (m0 : Ram) (cur : BitVec 32) (a : Addr) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, i => roundCost m0 cur a i +
    (if Matched m0 cur a i ∨ i+1 = 256 then 0 else scanCost m0 cur a fuel (i+1))

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
