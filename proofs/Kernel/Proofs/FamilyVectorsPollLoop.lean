import Kernel.Proofs.FamilyVectorsPollEntry
import Kernel.Proofs.BorrowFormsPollWait

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {i : Fin 16} {t : Addr} {k : Nat} {x y z w : View}

def probeCost (i : Fin 16) (t : Addr) (k : Nat) (m : Ram) : Nat :=
  if (fdWord t k m).msb then 4
  else if 31 < (fdWord t k m).toNat then 14
  else if ¬ FsRun.Fcntl.Valid (slotOf i t k m) then 18
  else if kindOf (slotOf i t k m) m = 4 then
    (if headerWord (slotOf i t k m) m 4 = 0 then 32 else 34)
  else if kindOf (slotOf i t k m) m = 3 then 38 else 29

def PipeGood (i : Fin 16) (t : Addr) (k : Nat) (m : Ram) : Prop :=
  (fdWord t k m).msb = false → (fdWord t k m).toNat ≤ 31 → PipeBound i t k m

theorem Head.probeAt (h : Head t k y) (st : Stack t) (hk : k < 32)
    (proc : y.regs[14] = Schedule.procAddr i) (net : fdWord t k y.ram ≠ 0x400)
    (good : PipeGood i t k y.ram) : Cert (probeCost i t k y.ram) y (Probed y) := by
  have fetch := h.fetch st hk
  by_cases neg : (fdWord t k y.ram).msb = true
  · rw [show probeCost i t k y.ram = 4 by simp [probeCost,neg]]
    refine fetch.weaken fun z f => ⟨?_,keeps f.keep (by decide),f.ram⟩
    rw [f.pc,ite_eq_left neg]
  have pos : (fdWord t k y.ram).msb = false := by simpa using neg
  by_cases big : 31 < (fdWord t k y.ram).toNat
  · rw [show probeCost i t k y.ram = 4+(3+(2+5)) by simp [probeCost,pos,big]]
    refine fetch.bind fun z1 f => ?_
    refine (f.classify h st hk pos).bind fun z2 c => ?_
    refine (c.bound net).bind fun z3 b => ?_
    have pc3 : z3.pc = 0x2087fa := by rw [b.pc,ite_eq_left big]
    refine (pollnval pc3).weaken fun z q => ⟨q.1,?_,?_⟩
    · exact ((keeps f.keep (by decide)).trans (keeps c.keep (by decide))).trans
        ((same_regs b.regs).trans (keeps q.2.1 (by decide)))
    · rw [q.2.2,b.ram,c.ram]
  have small : (fdWord t k y.ram).toNat ≤ 31 := by omega
  have pipes : PipeBound i t k y.ram := good pos small
  by_cases dead : ¬ FsRun.Fcntl.Valid (slotOf i t k y.ram)
  · have live := dead
    rw [show probeCost i t k y.ram = 4+(3+(2+(4+5))) by simp [probeCost,pos,big,dead]]
    refine fetch.bind fun z1 f => ?_
    refine (f.classify h st hk pos).bind fun z2 c => ?_
    refine (c.bound net).bind fun z3 b => ?_
    have pc3 : z3.pc = 0x2087e5 := by rw [b.pc,ite_eq_right big]
    have k01 : KeepsRegs [0,1,2,3] y.regs z3.regs :=
      ((keeps f.keep (by decide)).trans (keeps c.keep (by decide))).trans (same_regs b.regs)
    have proc3 : z3.regs[14] = Schedule.procAddr i := (k01 14 (by decide) (by decide)).trans proc
    have ax3 : z3.regs[0] = (fdWord t k y.ram).setWidth 64 := by rw [b.regs]; exact c.ax
    have ram3 : z3.ram = y.ram := by rw [b.ram,c.ram]
    refine (slot pc3 ax3 ram3 proc3 small).bind fun z4 q => ?_
    have pc4 : z4.pc = 0x2087fa := by rw [q.1,ite_eq_right live]
    refine (pollnval pc4).weaken fun z r => ⟨r.1,?_,?_⟩
    · exact (k01.trans (keeps q.2.2.1 (by decide))).trans (keeps r.2.1 (by decide))
    · rw [r.2.2,q.2.2.2,ram3]
  have live : FsRun.Fcntl.Valid (slotOf i t k y.ram) := Decidable.of_not_not dead
  have common : ∀ z1, Fetched t k y z1 → Cert (3+(2+4)) z1 (fun z4 => z4.pc = 0x2087fe ∧
      z4.regs[0] = (slotOf i t k y.ram).setWidth 64 ∧ KeepsRegs [0,1,2,3] y.regs z4.regs ∧
      z4.ram = y.ram) := by
    intro z1 f
    refine (f.classify h st hk pos).bind fun z2 c => ?_
    refine (c.bound net).bind fun z3 b => ?_
    have pc3 : z3.pc = 0x2087e5 := by rw [b.pc,ite_eq_right big]
    have k01 : KeepsRegs [0,1,2,3] y.regs z3.regs :=
      ((keeps f.keep (by decide)).trans (keeps c.keep (by decide))).trans (same_regs b.regs)
    have proc3 : z3.regs[14] = Schedule.procAddr i := (k01 14 (by decide) (by decide)).trans proc
    have ax3 : z3.regs[0] = (fdWord t k y.ram).setWidth 64 := by rw [b.regs]; exact c.ax
    have ram3 : z3.ram = y.ram := by rw [b.ram,c.ram]
    refine (slot pc3 ax3 ram3 proc3 small).weaken fun z4 q => ⟨?_,q.2.1,?_,?_⟩
    · rw [q.1,ite_eq_left live]
    · exact k01.trans (keeps q.2.2.1 (by decide))
    · rw [q.2.2.2,ram3]
  have head : ∀ z1, Fetched t k y z1 → Cert ((3+(2+4))+(7+3)) z1 (fun z6 =>
      z6.pc = (if kindOf (slotOf i t k y.ram) y.ram = 4 then 0x208730 else 0x208827) ∧
      z6.regs[0] = Kernel.Proofs.KernelObjects.FdPipe.ofilePointer (slotOf i t k y.ram) ∧
      z6.regs[2] = (kindOf (slotOf i t k y.ram) y.ram).setWidth 64 ∧
      KeepsRegs [0,1,2,3] y.regs z6.regs ∧ z6.ram = y.ram) := by
    intro z1 f
    refine (common z1 f).bind fun z4 q => ?_
    refine (ofile q.1 _ q.2.1 live).bind fun z5 o => ?_
    have ram5 : z5.ram = y.ram := by rw [o.2.2.2,q.2.2.2]
    refine (kind o.1 _ o.2.1 live).weaken fun z6 r => ⟨?_,?_,?_,?_,?_⟩
    · rw [r.1,ram5]
    · rw [r.2.2.1 0 (by decide) (by decide)]; exact o.2.1
    · rw [r.2.1,ram5]
    · exact (q.2.2.1.trans (keeps o.2.2.1 (by decide))).trans (keeps r.2.2.1 (by decide))
    · rw [r.2.2.2,ram5]
  by_cases w4 : kindOf (slotOf i t k y.ram) y.ram = 4
  · have obj := pipes live (.inl w4)
    by_cases none : headerWord (slotOf i t k y.ram) y.ram 4 = 0
    · rw [show probeCost i t k y.ram = 4+(((3+(2+4))+(7+3))+(4+(2+3))) by simp [probeCost,pos,big,live,w4,none]]
      refine fetch.bind fun z1 f => (head z1 f).bind fun z6 g => ?_
      have pc6 : z6.pc = 0x208730 := by rw [g.1,ite_eq_left w4]
      have hob : (objOf (slotOf i t k y.ram) z6.ram).toNat < 16 := by rw [g.2.2.2.2]; exact obj
      refine (writer pc6 _ g.2.1 live hob).bind fun z7 r => ?_
      have pc7 : z7.pc = 0x20885d := by rw [r.1,g.2.2.2.2,ite_eq_left none]
      refine (pollerr pc7).bind fun z8 e => ?_
      refine (merge e.1).weaken fun z m => ⟨m.1,?_,?_⟩
      · exact ((g.2.2.2.1.trans (keeps r.2.2.1 (by decide))).trans (keeps e.2.1 (by decide))).trans
          (keeps m.2.1 (by decide))
      · rw [m.2.2,e.2.2,r.2.2.2,g.2.2.2.2]
    · rw [show probeCost i t k y.ram = 4+(((3+(2+4))+(7+3))+(4+(4+3))) by
        (try simp at none); simp [probeCost,pos,big,live,w4,none]]
      refine fetch.bind fun z1 f => (head z1 f).bind fun z6 g => ?_
      have pc6 : z6.pc = 0x208730 := by rw [g.1,ite_eq_left w4]
      have hob : (objOf (slotOf i t k y.ram) z6.ram).toNat < 16 := by rw [g.2.2.2.2]; exact obj
      refine (writer pc6 _ g.2.1 live hob).bind fun z7 r => ?_
      have pc7 : z7.pc = 0x208747 := by rw [r.1,g.2.2.2.2,ite_eq_right none]
      refine (pollout pc7 _ hob r.2.1).bind fun z8 e => ?_
      refine (merge e.1).weaken fun z m => ⟨m.1,?_,?_⟩
      · exact ((g.2.2.2.1.trans (keeps r.2.2.1 (by decide))).trans (keeps e.2.1 (by decide))).trans
          (keeps m.2.1 (by decide))
      · rw [m.2.2,e.2.2,r.2.2.2,g.2.2.2.2]
  by_cases r3 : kindOf (slotOf i t k y.ram) y.ram = 3
  · have obj := pipes live (.inr r3)
    rw [show probeCost i t k y.ram = 4+(((3+(2+4))+(7+3))+(3+(9+3))) by simp [probeCost,pos,big,live,w4,r3]]
    refine fetch.bind fun z1 f => (head z1 f).bind fun z6 g => ?_
    have pc6 : z6.pc = 0x208827 := by rw [g.1,ite_eq_right w4]
    refine (other pc6).bind fun z7 o => ?_
    have pc7 : z7.pc = 0x208835 := by
      rw [o.1,g.2.2.1]
      simp [r3]
    have ax7 : z7.regs[0] = Kernel.Proofs.KernelObjects.FdPipe.ofilePointer (slotOf i t k y.ram) :=
      (o.2.1 0 (by decide) (by decide)).trans g.2.1
    have ram7 : z7.ram = y.ram := by rw [o.2.2,g.2.2.2.2]
    have hob : (objOf (slotOf i t k y.ram) z7.ram).toNat < 16 := by rw [ram7]; exact obj
    refine (reader pc7 _ ax7 live hob).bind fun z8 e => ?_
    refine (merge e.1).weaken fun z m => ⟨m.1,?_,?_⟩
    · exact ((g.2.2.2.1.trans (keeps o.2.1 (by decide))).trans (keeps e.2.1 (by decide))).trans
        (keeps m.2.1 (by decide))
    · rw [m.2.2,e.2.2,ram7]
  · rw [show probeCost i t k y.ram = 4+(((3+(2+4))+(7+3))+(3+3)) by
      (try simp at w4); (try simp at r3); simp [probeCost,pos,big,live,w4,r3]]
    refine fetch.bind fun z1 f => (head z1 f).bind fun z6 g => ?_
    have pc6 : z6.pc = 0x208827 := by rw [g.1,ite_eq_right w4]
    refine (other pc6).bind fun z7 o => ?_
    have pc7 : z7.pc = 0x208759 := by
      rw [o.1,g.2.2.1]
      simp
      exact r3
    refine (merge pc7).weaken fun z m => ⟨m.1,?_,?_⟩
    · exact (g.2.2.2.1.trans (keeps o.2.1 (by decide))).trans (keeps m.2.1 (by decide))
    · rw [m.2.2,o.2.2,g.2.2.2.2]

def RevField (t p : Addr) : Prop :=
  ∃ j, j < 32 ∧ (p.toNat = t.toNat - 344 + 8*j + 6 ∨ p.toNat = t.toNat - 344 + 8*j + 7)

theorem Stack.arr_nat (st : Stack t) (o : Nat) (ho : o ≤ 256) :
    (t - 344#64 + bump o).toNat = t.toNat - 344 + o := by
  have h : (t - 344#64).toNat = t.toNat - 344 := st.shift344
  have := st.hi
  show (t - 344#64 + BitVec.ofNat 64 o).toNat = _
  rw [addr_sum _ _ (by omega),h]

theorem bump_succ (k : Nat) : bump k + 1 = bump (k+1) := by
  unfold bump
  rw [BitVec.ofNat_add]
  rfl

structure Stepped (t : Addr) (k : Nat) (y z : View) : Prop where
  pc : z.pc = if y.regs[13] = bump (k+1) then 0x20886a else 0x20877c
  idx : z.regs[12] = bump (k+1)
  keep : KeepsRegs [0,1,2,3,12,15] y.regs z.regs
  frame : Frame (fun p => ¬ RevField t p) y.ram z.ram

theorem Head.step (h : Head t k y) (st : Stack t) (hk : k < 32)
    (proc : y.regs[14] = Schedule.procAddr i) (net : fdWord t k y.ram ≠ 0x400)
    (good : PipeGood i t k y.ram) :
    Cert (probeCost i t k y.ram + (1 + 5)) y (Stepped t k y) := by
  refine (h.probeAt st hk proc net good).bind fun z1 q => ?_
  have bp : z1.regs[5] = t - 8 := (q.keep 5 (by decide) (by decide)).trans h.bp
  have idx : z1.regs[12] = bump k := (q.keep 12 (by decide) (by decide)).trans h.idx
  refine (store st hk q.pc bp idx).bind fun z2 r => ?_
  obtain ⟨pc2,regs2,v,ram2⟩ := r
  refine (Borrow.poll_step pc2).weaken fun z3 a => ⟨?_,?_,?_,?_⟩
  · rw [a.pc,regs2,idx,bump_succ,
      (q.keep 13 (by decide) (by decide))]
  · rw [a.index,regs2,idx,bump_succ]
  · intro j hj nm
    rw [a.keep j hj (by simp at nm ⊢; omega),regs2]
    exact q.keep j hj (by simp at nm ⊢; omega)
  · have a0 := st.arr_nat (8*k+6) (by omega)
    rw [a.ram,ram2,← q.ram]
    refine Frame.afterWrite _ _ v (.refl _) (by have := st.hi; omega) ?_
    intro p hp lo hi
    apply hp
    refine ⟨k,hk,?_⟩
    rw [a0] at lo hi
    omega

theorem Stack.far (st : Stack t) {p : Addr} (hp : p.toNat < 0x1220000) : ¬ RevField t p := by
  rintro ⟨j,hj,e|e⟩ <;> (have := st.lo; omega)

theorem Stack.far_inside (st : Stack t) {a : Addr} {n : Nat} (h : Inside Workspace a n)
    (hi : a.toNat + n ≤ 0x1220000) : Inside (fun p => ¬ RevField t p) a n :=
  ⟨h.1,h.2.1,fun p _ hp => st.far (by omega)⟩

theorem Stack.off_rev (st : Stack t) {p : Addr} (hp : offStack t p) : ¬ RevField t p := by
  rintro ⟨j,hj,e|e⟩ <;> (unfold offStack Window at hp; have := st.lo; omega)

theorem Stack.entry_keep (st : Stack t) (hk : k < 32) (off n : Nat) (fit : off + n ≤ 6) :
    Inside (fun p => ¬ RevField t p) (t - 344#64 + bump (8*k + off)) n := by
  have a0 := st.arr_nat (8*k + off) (by omega)
  have := st.lo
  have := st.hi
  refine ⟨by rw [a0]; omega,by rw [a0]; omega,fun p lo hi => ?_⟩
  rw [a0] at lo hi
  rintro ⟨j,hj,e|e⟩ <;> omega

variable {m n : Ram}

theorem fd_keep (st : Stack t) (hk : k < 32) (fr : Frame (fun p => ¬ RevField t p) m n) :
    fdWord t k n = fdWord t k m :=
  fr.load (st.entry_keep hk 0 4 (by decide))

theorem slot_keep (st : Stack t) (small : (fdWord t k m).toNat ≤ 31)
    (fr : Frame (fun p => ¬ RevField t p) m n) (hk : k < 32) :
    slotOf i t k n = slotOf i t k m := by
  unfold slotOf
  rw [fd_keep st hk fr]
  have b := field_nat i (off := 0x308 + 4*(fdWord t k m).toNat) (by omega)
  have := i.isLt
  exact fr.load (st.far_inside (proc_inside i (off := 0x308 + 4*(fdWord t k m).toNat) (k := 2)
    (by omega)) (by rw [b]; omega))

theorem file_keep (st : Stack t) (s : BitVec 16) (live : FsRun.Fcntl.Valid s) (off : Nat)
    (ho : off ≤ 8) (fr : Frame (fun p => ¬ RevField t p) m n) :
    memLoad n (Kernel.Proofs.KernelObjects.FdPipe.Linked.fileField (s.toNat - 1) off) 32 =
      memLoad m (Kernel.Proofs.KernelObjects.FdPipe.Linked.fileField (s.toNat - 1) off) 32 := by
  have hb : s.toNat - 1 < 128 := by have := live.2; omega
  have b := Kernel.Proofs.KernelObjects.FdPipe.Linked.fileField_toNat (i := s.toNat - 1) (off := off)
    (by omega)
  exact fr.load (st.far_inside (FsRecovery.Close.file ⟨_,hb⟩ ho) (by rw [b]; omega))

theorem header_keep (st : Stack t) (s : BitVec 16) (obj : (objOf s m).toNat < 16)
    (eqo : objOf s n = objOf s m) (fr : Frame (fun p => ¬ RevField t p) m n) :
    headerWord s n 4 = headerWord s m 4 := by
  unfold headerWord
  rw [eqo]
  have b := Kernel.Proofs.KernelObjects.FdPipe.Linked.pipeField_toNat (i := (objOf s m).toNat) (off := 4)
    (by omega)
  exact fr.load (st.far_inside (FsRecovery.Close.pipe obj (off := 4) (n := 4) (by decide))
    (by rw [b]; omega))

theorem probeCost_keep (st : Stack t) (hk : k < 32) (pb : PipeGood i t k m)
    (fr : Frame (fun p => ¬ RevField t p) m n) :
    probeCost i t k n = probeCost i t k m ∧ PipeGood i t k n := by
  have hfd := fd_keep st hk fr
  by_cases neg : (fdWord t k m).msb = true
  · refine ⟨by simp [probeCost,hfd,neg],fun pos' => ?_⟩
    rw [hfd,neg] at pos'
    exact absurd pos' (by decide)
  have pos : (fdWord t k m).msb = false := by simpa using neg
  by_cases big : 31 < (fdWord t k m).toNat
  · refine ⟨by simp [probeCost,hfd,pos,big],fun _ small' => ?_⟩
    rw [hfd] at small'
    omega
  have small : (fdWord t k m).toNat ≤ 31 := by omega
  have hs := slot_keep (i := i) st small fr hk
  by_cases dead : ¬ FsRun.Fcntl.Valid (slotOf i t k m)
  · refine ⟨by simp [probeCost,hfd,pos,big,hs,dead],fun _ _ live => ?_⟩
    rw [hs] at live
    exact absurd live dead
  have live : FsRun.Fcntl.Valid (slotOf i t k m) := Decidable.of_not_not dead
  have hkind : kindOf (slotOf i t k m) n = kindOf (slotOf i t k m) m :=
    file_keep st _ live 4 (by decide) fr
  have hobj : objOf (slotOf i t k m) n = objOf (slotOf i t k m) m :=
    file_keep st _ live 8 (by decide) fr
  have good : PipeGood i t k n := by
    intro _ _ _ kinds
    rw [hs,hkind] at kinds
    rw [hs,hobj]
    exact pb pos small live kinds
  refine ⟨?_,good⟩
  by_cases w4 : kindOf (slotOf i t k m) m = 4
  · have obj := pb pos small live (.inl w4)
    have hh := header_keep st _ obj hobj fr
    unfold probeCost
    rw [hfd,hs,hkind,hh]
  · unfold probeCost
    rw [hfd,hs,hkind,ite_eq_right w4,ite_eq_right w4]

def rangeCost (c : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => c j + rangeCost c (j+1) n

theorem Cert.iterateSum {limit : Nat} (I : Nat → View → Prop) (c : Nat → Nat)
    (body : ∀ {j : Nat} {x : View}, j < limit → I j x → Cert (c j) x (I (j+1)))
    {j : Nat} {x : View} (left : Nat) (count : j + left = limit) (h : I j x) :
    Cert (rangeCost c j left) x (I limit) := by
  induction left generalizing j x with
  | zero =>
    have eq : j = limit := by omega
    subst eq
    exact .done h
  | succ n ih =>
    exact (body (by omega) h).bind fun _ nx => ih (by omega) nx

structure Loop (t : Addr) (cnt : Nat) (y : View) (j : Nat) (z : View) : Prop where
  pc : z.pc = if j = cnt then 0x20886a else 0x20877c
  bp : z.regs[5] = t - 8
  idx : j < cnt → z.regs[12] = bump j
  size : z.regs[13] = bump cnt
  keep : KeepsRegs [0,1,2,3,12,15] y.regs z.regs
  frame : Frame (fun p => ¬ RevField t p) y.ram z.ram

theorem bump_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) : bump a = bump b ↔ a = b := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    rwa [bump,bump,addr_nat ha,addr_nat hb] at this
  · intro e; rw [e]

def scanCost (i : Fin 16) (t : Addr) (cnt : Nat) (m : Ram) : Nat :=
  rangeCost (fun j => probeCost i t j m + (1 + 5)) 0 cnt

theorem Loop.body (st : Stack t) (cnt : Nat) (hc : cnt ≤ 32)
    (proc : y.regs[14] = Schedule.procAddr i)
    (nets : ∀ j < cnt, fdWord t j y.ram ≠ 0x400) (goods : ∀ j < cnt, PipeGood i t j y.ram)
    {j : Nat} {z : View} (hj : j < cnt) (l : Loop t cnt y j z) :
    Cert (probeCost i t j y.ram + (1 + 5)) z (Loop t cnt y (j+1)) := by
  have hk : j < 32 := by omega
  obtain ⟨ce,good⟩ := probeCost_keep st hk (goods j hj) l.frame
  have head : Head t j z := ⟨by rw [l.pc,ite_eq_right (by omega)],l.bp,l.idx hj⟩
  have proc' : z.regs[14] = Schedule.procAddr i := (l.keep 14 (by decide) (by decide)).trans proc
  have net : fdWord t j z.ram ≠ 0x400 := by rw [fd_keep st hk l.frame]; exact nets j hj
  rw [← ce]
  refine (head.step st hk proc' net good).weaken fun w s => ⟨?_,?_,?_,?_,?_,?_⟩
  · have inj := bump_inj (Nat.lt_of_le_of_lt hc (by decide))
      (Nat.lt_of_le_of_lt (show j+1 ≤ 32 by omega) (by decide))
    rw [s.pc,l.size]
    by_cases e : j + 1 = cnt
    · rw [ite_eq_left (inj.mpr e.symm),ite_eq_left e]
    · rw [ite_eq_right (fun h => e (inj.mp h).symm),ite_eq_right e]
  · exact (s.keep 5 (by decide) (by decide)).trans l.bp
  · intro _; exact s.idx
  · exact (s.keep 13 (by decide) (by decide)).trans l.size
  · exact l.keep.trans s.keep
  · exact l.frame.trans s.frame

theorem Saved.after_scan {ret : Addr} (h : Saved i t ret x m) (st : Stack t)
    (fr : Frame (fun p => ¬ RevField t p) m n) : Saved i t ret x n := by
  have := st.lo
  refine ⟨UserCopy.Words.frame h.words st.saves (fr.mono ?_),h.args.frame st (fr.mono ?_),?_,
    h.frame.trans (fr.mono fun p hp => st.off_rev hp.1)⟩
  · intro p hp
    rw [st.shift48] at hp
    unfold Window at hp
    rintro ⟨j,hj,e|e⟩ <;> omega
  · intro p hp
    unfold Window at hp
    rintro ⟨j,hj,e|e⟩ <;> omega
  · have dl : deadline i n = deadline i m :=
      (fr.mono fun p hp => st.off_rev hp).load (n := 64) (st.field i (off := 768) (by decide))
    rw [dl]
    exact h.clock

theorem AtScan.scanAll {ret : Addr} (h : AtScan i t ret x y) (st : Stack t) (ne : count x ≠ 0)
    (small : (count x).toNat ≤ 32)
    (nets : ∀ j < (count x).toNat, fdWord t j y.ram ≠ 0x400)
    (goods : ∀ j < (count x).toNat, PipeGood i t j y.ram) :
    Cert (scanCost i t (count x).toNat y.ram) y (fun z => z.pc = 0x20886a ∧
      Scanned i t ret z.regs[15] x z ∧ Frame (fun p => ¬ RevField t p) y.ram z.ram) := by
  have nz : 0 ≠ (count x).toNat := fun e => ne (BitVec.eq_of_toNat_eq (by rw [← e]; rfl))
  have l0 : Loop t (count x).toNat y 0 y := by
    refine ⟨?_,h.bp,fun _ => ?_,?_,KeepsRegs.refl _ _,.refl _⟩
    · rw [h.pc,ite_eq_right ne,ite_eq_right nz]
    · rw [h.index ne]; rfl
    · rw [h.size]; unfold bump; simp
  have run := Cert.iterateSum (Loop t (count x).toNat y) (fun j => probeCost i t j y.ram + (1 + 5))
    (fun hj l => Loop.body st _ small h.proc nets goods hj l) (count x).toNat (by omega) l0
  refine run.weaken fun z l => ⟨?_,⟨h.toSaved.after_scan st l.frame,?_,l.bp,?_,rfl⟩,l.frame⟩
  · rw [l.pc,ite_eq_left rfl]
  · exact (l.keep 4 (by decide) (by decide)).trans h.sp
  · exact (l.keep 14 (by decide) (by decide)).trans h.proc

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
