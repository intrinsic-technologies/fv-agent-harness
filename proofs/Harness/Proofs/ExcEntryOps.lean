import Harness.Proofs.ExcEntryBytes
import Harness.Proofs.ChannelOps
import Harness.Proofs.SchedBase
import Harness.Proofs.SyscallEntry

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.ExcEntry
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add)
open Channel
open Sched (R M D Slot proc field fieldNat)
open Trap (StackBacked kstackTf kstackTop)
variable {r : KernelRun} {k l u : Nat} {root sp ret p q a tf : Word} {slot : Slot}

def UserCS (cs : Word) : Prop := cs.extractLsb' 0 8 &&& 3 = 3

theorem clearDirection (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0xfc]) :
    Retained r k root (p+1) ∧ dfBit (stage r (k+1)).RFLAGS = 0 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+1) (cld_effect_step p) (cld_effect_exact p) h.pc part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]
  exact e.writes

theorem testUser (o : Ordinary r) (h : Reached r k root p)
    (off : BitVec 8) (pos : R r k 4 + off.signExtend 64 = a)
    (c : Cell (M r k) a) (user : UserCS (D r k a 64))
    (part : Slice p (0xf6 :: (AddrMode.sib 4 none 0 (.d8 off)).modrm 0 ::
      ((AddrMode.sib 4 none 0 (.d8 off)).tail ++ [3]))) :
    Retained r k root (p+5) ∧ cc (stage r (k+1)) 4 = false := by
  have b := c.writable.toBacked
  obtain ⟨t,fl⟩ := testMem8Imm8Step o h (.sib 4 none 0 (.d8 off)) (by constructor; decide; intro e; cases e) rfl rfl 3 part
    (a := a) pos ⟨b.lo,Nat.le_trans (by omega) b.hi,fun j hj => b.live j (by omega)⟩
  have v := X86Proofs.Refine.extractLsb'_memLoad (M r k) a (n := 64) 0 8
    (by decide) (by decide) (by decide)
  rw [show a + BitVec.ofNat 64 (0 / 8) = a from BitVec.add_zero _] at v
  rw [AddrMode.tail_length_sib,Disp.bytes_length_d8] at t
  unfold UserCS D at user
  refine ⟨t,fl.trans ?_⟩
  change decide (D r k a 8 &&& 3 = 0) = false
  unfold D
  rw [← v,user]; decide

structure Saving (r : KernelRun) (k l : Nat) (root p sp : Word) (vs : List Word) : Prop where
  dest : Reached r l root p
  ptr : R r l 4 = sp
  regs : ∀ j, j ≠ 4 → R r l j = R r k j
  flow : Flow r k l (StackPart kstackTop)
  stack : StackBacked (M r l)
  image : Words (M r l) sp vs

theorem Saving.step {vs : List Word} (s : Saving r k l root p sp vs)
    {j : BitVec 5} (ne : j ≠ 4) (hi : a.toNat + 8 ≤ kstackTop.toNat)
    (eq : a + 8 = sp) (v : Pushed r l root q a (R r l j)) :
    Saving r k (l+1) root q a (R r k j :: vs) := by
  have f := Flow.push v hi
  refine ⟨v.dest,v.ptr,fun i ni => (v.regs i ni).trans (s.regs i ni),s.flow.trans f,
    s.stack.flow f,⟨f.cell v.entry,v.top.trans (s.regs j ne)⟩,?_⟩
  rw [eq]
  apply s.image.above
  intro x lo hx
  rw [v.store _ hx]
  apply memStore_getElem?_of_ne
  intro i lt hit
  have := v.entry.hi
  have ha := small_add (a := a) (i := i) (by omega)
  have hb := stepUp v.entry
  rw [hit] at ha
  rw [eq] at hb
  omega

def faultTail (r : KernelRun) (k : Nat) : List Word :=
  [D r k 0x123ffc8 64,D r k 0x123ffd0 64,D r k 0x123ffd8 64,D r k 0x123ffe0 64,
   D r k 0x123ffe8 64,D r k 0x123fff0 64,D r k 0x123fff8 64]

def faultImage (r : KernelRun) (k : Nat) : List Word :=
  [R r k 15,R r k 14,R r k 13,R r k 12,R r k 11,R r k 10,R r k 9,R r k 8,
   R r k 5,R r k 7,R r k 6,R r k 2,R r k 1,R r k 3,R r k 0] ++ faultTail r k

theorem saveGprs (o : Ordinary r) (h : Reached r k root 0x207470)
    (ptr : R r k 4 = 0x123ffc8) (stk : StackBacked (M r k)) (user : UserCS (D r k 0x123ffe0 64)) :
    Saving r k (k+18) root 0x207493 kstackTf (faultImage r k) ∧ dfBit (stage r (k+1)).RFLAGS = 0 := by
  obtain ⟨c,df⟩ := clearDirection o h b207470
  have cs : Cell (M r k) 0x123ffe0 := stk.cell (by decide) (by decide)
  obtain ⟨t,z⟩ := testUser (a := 0x123ffe0) o c.dest 24
    (by rw [show R r (k+1) 4 = 0x123ffc8 from (c.regs 4).trans ptr]; decide)
    (cs.transport c.below) (by rw [show D r (k+1) 0x123ffe0 64 = D r k 0x123ffe0 64 from cs.load c.below]; exact user) b207471
  have br := cond32 o t.dest 4 0x24 false z b207476 (by decide)
  have st := (c.still.trans t.still).trans br.still
  have regs (j) : R r (k+3) j = R r k j := (br.regs j).trans ((t.regs j).trans (c.regs j))
  have w : Words (M r k) 0x123ffc8 (faultTail r k) :=
    ⟨⟨stk.cell (by decide) (by decide),rfl⟩,⟨stk.cell (by decide) (by decide),rfl⟩,
     ⟨stk.cell (by decide) (by decide),rfl⟩,⟨cs,rfl⟩,⟨stk.cell (by decide) (by decide),rfl⟩,
     ⟨stk.cell (by decide) (by decide),rfl⟩,⟨stk.cell (by decide) (by decide),rfl⟩,True.intro⟩
  have s0 : Saving r k (k+3) root 0x20747c 0x123ffc8 (faultTail r k) :=
    ⟨br.dest,(regs 4).trans ptr,fun j _ => regs j,.plain st,
     stk.flow (Flow.plain (P := StackPart kstackTop) st),w.above (.plain st.frame)⟩
  have p0 := push (a := 0x123ffc0) o s0.dest
    (by change R r _ 4 - 8 = _; rw [s0.ptr]; decide) (s0.stack.cell (by decide) (by decide))
    0x50 (by unfold PushOpcode; decide) b20747c
  have s1 := s0.step (a := 0x123ffc0) (j := 0) (by decide) (by decide) (by decide) p0
  have p1 := push (a := 0x123ffb8) o s1.dest
    (by change R r _ 4 - 8 = _; rw [s1.ptr]; decide) (s1.stack.cell (by decide) (by decide))
    0x53 (by unfold PushOpcode; decide) b20747d
  have s2 := s1.step (a := 0x123ffb8) (j := 3) (by decide) (by decide) (by decide) p1
  have p2 := push (a := 0x123ffb0) o s2.dest
    (by change R r _ 4 - 8 = _; rw [s2.ptr]; decide) (s2.stack.cell (by decide) (by decide))
    0x51 (by unfold PushOpcode; decide) b20747e
  have s3 := s2.step (a := 0x123ffb0) (j := 1) (by decide) (by decide) (by decide) p2
  have p3 := push (a := 0x123ffa8) o s3.dest
    (by change R r _ 4 - 8 = _; rw [s3.ptr]; decide) (s3.stack.cell (by decide) (by decide))
    0x52 (by unfold PushOpcode; decide) b20747f
  have s4 := s3.step (a := 0x123ffa8) (j := 2) (by decide) (by decide) (by decide) p3
  have p4 := push (a := 0x123ffa0) o s4.dest
    (by change R r _ 4 - 8 = _; rw [s4.ptr]; decide) (s4.stack.cell (by decide) (by decide))
    0x56 (by unfold PushOpcode; decide) b207480
  have s5 := s4.step (a := 0x123ffa0) (j := 6) (by decide) (by decide) (by decide) p4
  have p5 := push (a := 0x123ff98) o s5.dest
    (by change R r _ 4 - 8 = _; rw [s5.ptr]; decide) (s5.stack.cell (by decide) (by decide))
    0x57 (by unfold PushOpcode; decide) b207481
  have s6 := s5.step (a := 0x123ff98) (j := 7) (by decide) (by decide) (by decide) p5
  have p6 := push (a := 0x123ff90) o s6.dest
    (by change R r _ 4 - 8 = _; rw [s6.ptr]; decide) (s6.stack.cell (by decide) (by decide))
    0x55 (by unfold PushOpcode; decide) b207482
  have s7 := s6.step (a := 0x123ff90) (j := 5) (by decide) (by decide) (by decide) p6
  have p7 := pushHi (a := 0x123ff88) o s7.dest
    (by change R r _ 4 - 8 = _; rw [s7.ptr]; decide) (s7.stack.cell (by decide) (by decide))
    0x50 (by unfold PushOpcode; decide) b207483
  have s8 := s7.step (a := 0x123ff88) (j := 8) (by decide) (by decide) (by decide) p7
  have p8 := pushHi (a := 0x123ff80) o s8.dest
    (by change R r _ 4 - 8 = _; rw [s8.ptr]; decide) (s8.stack.cell (by decide) (by decide))
    0x51 (by unfold PushOpcode; decide) b207485
  have s9 := s8.step (a := 0x123ff80) (j := 9) (by decide) (by decide) (by decide) p8
  have p9 := pushHi (a := 0x123ff78) o s9.dest
    (by change R r _ 4 - 8 = _; rw [s9.ptr]; decide) (s9.stack.cell (by decide) (by decide))
    0x52 (by unfold PushOpcode; decide) b207487
  have s10 := s9.step (a := 0x123ff78) (j := 10) (by decide) (by decide) (by decide) p9
  have p10 := pushHi (a := 0x123ff70) o s10.dest
    (by change R r _ 4 - 8 = _; rw [s10.ptr]; decide) (s10.stack.cell (by decide) (by decide))
    0x53 (by unfold PushOpcode; decide) b207489
  have s11 := s10.step (a := 0x123ff70) (j := 11) (by decide) (by decide) (by decide) p10
  have p11 := pushHi (a := 0x123ff68) o s11.dest
    (by change R r _ 4 - 8 = _; rw [s11.ptr]; decide) (s11.stack.cell (by decide) (by decide))
    0x54 (by unfold PushOpcode; decide) b20748b
  have s12 := s11.step (a := 0x123ff68) (j := 12) (by decide) (by decide) (by decide) p11
  have p12 := pushHi (a := 0x123ff60) o s12.dest
    (by change R r _ 4 - 8 = _; rw [s12.ptr]; decide) (s12.stack.cell (by decide) (by decide))
    0x55 (by unfold PushOpcode; decide) b20748d
  have s13 := s12.step (a := 0x123ff60) (j := 13) (by decide) (by decide) (by decide) p12
  have p13 := pushHi (a := 0x123ff58) o s13.dest
    (by change R r _ 4 - 8 = _; rw [s13.ptr]; decide) (s13.stack.cell (by decide) (by decide))
    0x56 (by unfold PushOpcode; decide) b20748f
  have s14 := s13.step (a := 0x123ff58) (j := 14) (by decide) (by decide) (by decide) p13
  have p14 := pushHi (a := 0x123ff50) o s14.dest
    (by change R r _ 4 - 8 = _; rw [s14.ptr]; decide) (s14.stack.cell (by decide) (by decide))
    0x57 (by unfold PushOpcode; decide) b207491
  have s15 := s14.step (a := 0x123ff50) (j := 15) (by decide) (by decide) (by decide) p14
  exact ⟨s15,df⟩

def ist (i : Nat) : Word := num (0x121ffd8 + 8*i)
def dst (i : Nat) : Word := num (0x123ffd8 + 8*i)

private theorem istNat (i : Nat) (hi : i < 5) : (ist i).toNat = 0x121ffd8 + 8*i := by
  unfold ist num
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem dstNat (i : Nat) (hi : i < 5) : (dst i).toNat = 0x123ffd8 + 8*i := by
  unfold dst num
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

structure Copying (r : KernelRun) (k l : Nat) (root p : Word) (n : Nat) : Prop where
  dest : Reached r l root p
  ptr : R r l 4 = 0x121ffd0
  regs : ∀ j, j ≠ 4 → j ≠ 0 → R r l j = R r k j
  stack : StackBacked (M r l)
  flow : Flow r k l (StackPart kstackTop)
  saved : Contains (M r l) 0x121ffd0 (R r k 0)
  src : ∀ i < 5, D r l (ist i) 64 = D r k (ist i) 64
  copied : ∀ i < n, D r l (dst i) 64 = D r k (ist i) 64

theorem startCopy (o : Ordinary r) (h : Reached r k root 0x2071f0)
    (ptr : R r k 4 = 0x121ffd8) (stk : StackBacked (M r k)) (user : UserCS (D r k 0x121ffe0 64)) :
    Copying r k (k+4) root 0x207224 0 ∧ dfBit (stage r (k+1)).RFLAGS = 0 := by
  obtain ⟨c,df⟩ := clearDirection o h b2071f0
  have cs : Cell (M r k) 0x121ffe0 := stk.cell (by decide) (by decide)
  obtain ⟨t,z⟩ := testUser (a := 0x121ffe0) o c.dest 8
    (by rw [show R r (k+1) 4 = 0x121ffd8 from (c.regs 4).trans ptr]; decide)
    (cs.transport c.below) (by rw [show D r (k+1) 0x121ffe0 64 = D r k 0x121ffe0 64 from cs.load c.below]; exact user) b2071f1
  have take : cc (stage r (k+2)) 5 = true := by
    rw [cc,condHolds_5,←condHolds_4,←cc,z]; rfl
  have br := cond8 o t.dest 5 0x2b true take b2071f6 (by decide)
  have st := (c.still.trans t.still).trans br.still
  have regs (j) : R r (k+3) j = R r k j := (br.regs j).trans ((t.regs j).trans (c.regs j))
  have v := push (a := 0x121ffd0) o br.dest
    (by change R r (k+3) 4 - 8 = _; rw [regs,ptr]; decide)
    ((stk.cell (a := 0x121ffd0) (by decide) (by decide)).transport st.frame)
    0x50 (by unfold PushOpcode; decide) b207223
  have f := (Flow.plain st).trans (Flow.push (z := 0x121ffd8) v (by decide))
  have g : Flow r k (k+4) (StackPart kstackTop) :=
    f.allow fun _ hx => ⟨hx.1,Nat.lt_of_lt_of_le hx.2 (by decide)⟩
  refine ⟨⟨v.dest,v.ptr,fun j ne _ => (v.regs j ne).trans (regs j),stk.flow g,g,
    ⟨v.keep v.entry,v.top.trans (regs 0)⟩,?_,by intros; omega⟩,df⟩
  intro i hi
  have := istNat i hi
  apply flowMemLoadEq f _ _ (by omega)
  intro j hj hit
  have lo := hit.2
  change _ < 0x121ffd8 at lo
  rw [small_add (by omega)] at lo
  omega

theorem Copying.step {n : Nat} (s : Copying r k l root p n) (o : Ordinary r)
    (hn : n < 5) (off : BitVec 8) (abs : BitVec 32)
    (srcEq : 0x121ffd0 + off.signExtend 64 = ist n) (dstEq : abs.signExtend 64 = dst n)
    (rd : Slice p (0x48 :: 0x8b :: (AddrMode.sib 4 none 0 (.d8 off)).modrm 0 ::
      (AddrMode.sib 4 none 0 (.d8 off)).tail))
    (wr : Slice (p+5) (0x48 :: 0x89 :: (AddrMode.abs none 0 abs).modrm 0 ::
      (AddrMode.abs none 0 abs).tail)) :
    Copying r k (l+2) root (p+5+8) (n+1) := by
  have srcN := istNat n hn
  have dstN := dstNat n hn
  have := stackFloor_max
  have read := Dispatch.load64Step (a := ist n) o s.dest 0x48 (by decide) 0
    (.sib 4 none 0 (.d8 off)) (by constructor; decide; intro e; cases e) rfl rfl rd
    (by change R r l 4 + off.signExtend 64 = _; rw [s.ptr,srcEq])
    (s.stack.cell (by omega) (by omega)).writable.toBacked
  rw [AddrMode.tail_length_sib,Disp.bytes_length_d8] at read
  have c : Cell (M r (l+1)) (dst n) :=
    (s.stack.cell (a := dst n) (by omega) (by omega)).transport read.below
  obtain ⟨d,after,_,_,regs,f⟩ := Trap.store64Step (dst := dst n) o read.dest 0x48 (by decide)
    (.abs none 0 abs) (by change (none : Option (BitVec 4)) ≠ some 4; decide) rfl rfl 0 wr dstEq c.writable (by omega)
  rw [AddrMode.tail_length_abs] at d
  have flow := (Flow.plain read.still).trans f
  have g : Flow r l (l+2) (StackPart kstackTop) := flow.allow (by
    intro x hx; change 0x1200000 ≤ x.toNat ∧ x.toNat < 0x1240000; omega)
  have keep (x : Word) (lo : x.toNat + 8 ≤ (dst n).toNat) : D r (l+2) x 64 = D r l x 64 := by
    apply flowMemLoadEq flow _ _ (by omega)
    intro j hj hit
    have := hit.1
    rw [small_add (by omega)] at this
    omega
  refine ⟨d,(regs 4).trans ((read.other 4 (by decide)).trans s.ptr),
    fun j ne nz => (regs j).trans ((read.other j nz).trans (s.regs j ne nz)),
    s.stack.flow g,s.flow.trans g,⟨g.cell s.saved.toCell,
      (keep _ (by change 0x121ffd0 + 8 ≤ _; omega)).trans s.saved.value⟩,?_,?_⟩
  · intro i hi
    exact (keep _ (by rw [istNat i hi]; omega)).trans (s.src i hi)
  intro i hi
  by_cases e : i = n
  · subst i
    have eq : D r (l+2) (dst n) 64 =
        memLoad (memStore (M r (l+1)) (dst n) (R r (l+1) 0)) (dst n) 64 := by
      apply Sched.loadEq
      intro j hj
      exact after _ (by rw [small_add (by omega)]; omega)
    exact eq.trans ((memLoad_memStore _ _ (by decide) (by decide) _).trans
      (read.val.trans (s.src n hn)))
  have lt : i < n := by omega
  exact (keep _ (by rw [dstNat i (by omega)]; omega)).trans (s.copied i lt)

theorem badPrepare (o : Ordinary r) (h : Reached r k root 0x200d96)
    (live : LiveTables (M r k)) (di : R r k 7 = tf)
    (cur : D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val) :
    Reached r (k+8) root 0x200dbc ∧ Still r k (k+8) ∧ R r (k+8) 7 = proc slot ∧
    R r (k+8) 3 = tf ∧ R r (k+8) 6 = 11 ∧ R r (k+8) 4 = R r k 4 := by
  have u1 := Dispatch.load32LowStep o h 0 (.rip 0xc454) (by decide) rfl rfl b200d96
    (a := 0x20d1f0) rfl (live.backed (by decide) (by decide))
  have u2 := mov32Imm32Step o u1.dest 0xb9 (by unfold MovImmOpcode; decide) 0xffffffff b200d9c
  have ax : reg (stage r (k+2)) 0 = num slot.val := by
    rw [u2.other 0 (by decide)]
    exact u1.val.trans ((num_word_eq_memLoad32 _ _).trans
      ((congrArg (BitVec.setWidth 64) cur).trans (ofNat32_setWidth64 (by omega))))
  obtain ⟨u3,f3⟩ := cmp64RRStep o u2.dest 0x48 0xc8 (by decide) rfl b200da1
  have no : cc (stage r (k+3)) 4 = false := by
    rw [cc,f3,condHolds_4,cmpSpec_ZF,beq_eq_false_iff_ne]
    change reg (stage r (k+2)) 0 ≠ reg (stage r (k+2)) 1
    erw [ax,u2.val]
    exact (by decide : ∀ s : Slot, num s.val ≠ 0xffffffff) slot
  have u4 := cond8 o u3.dest 4 0x29 false no b200da4 (by decide)
  have u5 := mov64RRStep o u4.dest 0x48 0xfb (by decide) rfl b200da6
  have u6 := imul64Imm32Step o u5.dest 0x48 0xc0 (by decide) rfl 912 b200da9
  have u7 := lea64Step o u6.dest 0x48 (by decide) 7 (.base 0 (.d32 0x20d210)) (by decide) rfl rfl b200db0
  have u8 := mov32Imm32Step o u7.dest 0xbe (by unfold MovImmOpcode; decide) 11 b200db7
  have st := ((u1.still.trans u2.still).trans (u3.still.trans u4.still)).trans
    ((u5.still.trans u6.still).trans (u7.still.trans u8.still))
  refine ⟨u8.dest,st,(u8.other 7 (by decide)).trans (u7.val.trans ?_),?_,u8.val,?_⟩
  · change reg (stage r (k+6)) 0 + 0x20d210 = _
    have mul : reg (stage r (k+6)) 0 =
        BitVec.ofInt 64 ((reg (stage r (k+5)) 0).toInt * (912 : Word).toInt) := u6.val
    rw [mul,u5.other 0 (by decide),u4.regs 0,u3.regs 0,ax]
    exact (by decide : ∀ s : Slot, BitVec.ofInt 64 ((num s.val).toInt * (912 : Word).toInt) +
      0x20d210 = proc s) slot
  · unfold R
    rw [u8.other 3 (by decide),u7.other 3 (by decide),u6.other 3 (by decide)]
    apply u5.val.trans
    change reg (stage r (k+4)) 7 = _
    rw [u4.regs 7,u3.regs 7,u2.other 7 (by decide),u1.other 7 (by decide)]
    exact di
  · unfold R
    rw [u8.other 4 (by decide),u7.other 4 (by decide),u6.other 4 (by decide),u5.other 4 (by decide),
      u4.regs 4,u3.regs 4,u2.other 4 (by decide),u1.other 4 (by decide)]

end JobChannel.HTTPS.Agent.Low.ExcEntry
