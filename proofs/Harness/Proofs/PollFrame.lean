import Harness.Proofs.PollLookup
import Harness.Proofs.IoBuffer
import Harness.Proofs.SchedFirstOps

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (cmp64Imm8Step cmpMem64Step load32LowStep store32ImmStep)
open _root_.JobChannel.HTTPS.Agent.Low.Trap (mov64Imm32Step)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)

variable {root ret sp p q : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}

open IoBytes

variable {who : Fin 16} {buf : Word} {entry n : Nat}

def pollSp (r : KernelRun) (k : Nat) := reg (stage r k) 4 - 48 - 296

theorem pollLe (a : Entering r k root 0x208680 ret 6) :
    (pollSp r k).toNat ≤ (reg (stage r k) 4 - 48).toNat ∧
    (reg (stage r k) 4 - 48).toNat ≤ (reg (stage r k) 4).toNat := by
  have lo := a.stack.words.first.lo
  unfold pollSp
  simp only [BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl,
    show (296 : Word).toNat = 296 from rfl]
  omega

structure PollCopy (r : KernelRun) (k l : Nat) (root ret buf : Word) (who : Fin 16) (n : Nat) : Prop where
  arg : AtCall r l root 0x205970 0x2086cb (pollSp r k - 8) (Roles.procAddr who) (pollSp r k) buf (num (n*8))
  space : Space (r.state l).cpu.external (pollSp r k - 8) 11
  image : Words (r.state l).cpu.external (reg (stage r k) 4 - 48) (readStack r k ret).tail
  proc : reg (stage r l) 14 = Roles.procAddr who
  count : reg (stage r l) 13 = num n
  bytes : reg (stage r l) 15 = num (n*8)
  bp : reg (stage r l) 5 = reg (stage r k) 4 - 8
  timeout : reg (stage r l) 12 = reg (stage r k) 1
  ufds : reg (stage r l) 3 = buf
  flow : Flow r k l (StackPart (reg (stage r k) 4))

theorem sysPoll_to_copy (o : Ordinary r) (a : Entering r k root 0x208680 ret 6)
    (di : reg (stage r k) 7 = Roles.procAddr who) (si : reg (stage r k) 6 = buf)
    (cnt : reg (stage r k) 2 = num n) (cap : n ≤ 32)
    (room : Space (r.state k).cpu.external (pollSp r k) 12) :
    PollCopy r k (k+20) root ret buf who n := by
  obtain ⟨d,_,keep,pre⟩ := pollLimitCheck o a
  have small : ¬ 32 < (reg (stage r k) 2).toNat := by
    rw [cnt,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [ite_eq_right small] at d
  have first : Entering r (k+3) root 0x208691 ret 6 := ⟨d,a.stack.still pre (keep 4 (by decide)),a.low⟩
  have f := ioSave o first b208691 b208692 b208695 b208697 b208699 b20869b b20869d
  have saved : Words (r.state (k+10)).cpu.external (reg (stage r k) 4 - 48) (readStack r k ret).tail := by
    have w := f.words
    simp only [readStack,List.tail_cons,keep 4 (by decide),keep 3 (by decide),keep 12 (by decide),keep 13 (by decide),
      keep 14 (by decide),keep 15 (by decide),keep 5 (by decide)] at w
    exact w
  have front : Flow r k (k+10) (StackPart (reg (stage r k) 4)) := by
    have fl := f.flow
    rw [keep 4 (by decide)] at fl
    exact (Flow.plain pre).trans fl
  have s0 : Changed r (k+10) root 0x2086a5 4 (reg (stage r (k+10)) 4 - 296) :=
    ioSub32 o f.dest 296 b20869e
  have s1 : Changed r (k+11) root 0x2086a8 12 (reg (stage r (k+11)) 1) :=
    mov64RRStep o s0.dest 0x49 0xcc (by decide) rfl b2086a5
  have s2 : Changed r (k+12) root 0x2086ab 13 (reg (stage r (k+12)) 2) :=
    mov64RRStep o s1.dest 0x49 0xd5 (by decide) rfl b2086a8
  have s3 : Changed r (k+13) root 0x2086ae 3 (reg (stage r (k+13)) 6) :=
    mov64RRStep o s2.dest 0x48 0xf3 (by decide) rfl b2086ab
  have s4 : Changed r (k+14) root 0x2086b1 14 (reg (stage r (k+14)) 7) :=
    mov64RRStep o s3.dest 0x49 0xfe (by decide) rfl b2086ae
  have s5 : Changed r (k+15) root 0x2086b9 15 ((reg (stage r (k+15)) 2 <<< 3) + 0#64) :=
    lea64Step o s4.dest 0x4c (by decide) 7 (.abs (some 2) 3 0) (by decide) rfl rfl b2086b1
  have s6 : Changed r (k+16) root 0x2086c0 6 (reg (stage r (k+16)) 5 + 0xfffffffffffffeb0) :=
    lea64Step o s5.dest 0x48 (by decide) 6 (.base 5 (.d32 0xfffffeb0)) (by decide) rfl rfl b2086b9
  have s7 : Changed r (k+17) root 0x2086c3 2 (reg (stage r (k+17)) 3) :=
    mov64RRStep o s6.dest 0x48 0xda (by decide) rfl b2086c0
  have s8 : Changed r (k+18) root 0x2086c6 1 (reg (stage r (k+18)) 15) :=
    mov64RRStep o s7.dest 0x4c 0xf9 (by decide) rfl b2086c3
  have st : Still r (k+10) (k+19) := (((s0.still.trans s1.still).trans (s2.still.trans s3.still)).trans
    ((s4.still.trans s5.still).trans (s6.still.trans s7.still))).trans s8.still
  have ptr : reg (stage r (k+19)) 4 = pollSp r k := by
    rw [s8.other 4 (by decide),s7.other 4 (by decide),s6.other 4 (by decide),s5.other 4 (by decide),
        s4.other 4 (by decide),s3.other 4 (by decide),s2.other 4 (by decide),s1.other 4 (by decide),
        s0.val,f.pos,keep 4 (by decide)]
    rfl
  have avail := flowSpace (front.trans (.plain st)) room
  have step : Pushed r (k+19) root 0x205970 (pollSp r k - 8) 0x2086cb :=
    call o s8.dest (by rw [ptr]) avail.fst 0xffffd2a5 b2086c6 (by decide)
  obtain ⟨l0,l1⟩ := pollLe a
  have after : Flow r (k+10) (k+20) (StackPart (reg (stage r k) 4 - 48)) :=
    (Flow.plain st).trans (Flow.push step (Nat.le_trans (sub8Bound avail.fst) l0))
  have dx : reg (stage r (k+12)) 2 = num n := by
    rw [s1.other 2 (by decide),s0.other 2 (by decide),f.regs 2 (by decide) (by decide),keep 2 (by decide),cnt]
  have proc : reg (stage r (k+14)) 7 = Roles.procAddr who := by
    rw [s3.other 7 (by decide),s2.other 7 (by decide),s1.other 7 (by decide),s0.other 7 (by decide),
        f.regs 7 (by decide) (by decide),keep 7 (by decide),di]
  have bx : reg (stage r (k+17)) 3 = buf := by
    rw [s6.other 3 (by decide),s5.other 3 (by decide),s4.other 3 (by decide),s3.val,
        s2.other 6 (by decide),s1.other 6 (by decide),s0.other 6 (by decide),
        f.regs 6 (by decide) (by decide),keep 6 (by decide),si]
  have bp : reg (stage r (k+16)) 5 = reg (stage r k) 4 - 8 := by
    rw [s5.other 5 (by decide),s4.other 5 (by decide),s3.other 5 (by decide),s2.other 5 (by decide),
        s1.other 5 (by decide),s0.other 5 (by decide),f.bp,keep 4 (by decide)]
  have sz : reg (stage r (k+18)) 15 = num (n*8) := by
    rw [s7.other 15 (by decide),s6.other 15 (by decide),s5.val,BitVec.add_zero,s4.other 2 (by decide),
        s3.other 2 (by decide),s2.other 2 (by decide),dx]
    apply BitVec.eq_of_toNat_eq
    unfold num
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega : n < 2^64)]
  refine ⟨⟨step.dest,step.ptr,step.keep avail.fst,step.top,?_,?_,?_,?_⟩,avail.rest.move (fun _ c => step.keep c),
    ioWords saved after,?_,?_,?_,?_,?_,?_,front.trans (ioWiden after l1)⟩
  · rw [step.regs 7 (by decide),s8.other 7 (by decide),s7.other 7 (by decide),s6.other 7 (by decide),
        s5.other 7 (by decide),s4.other 7 (by decide),proc]
  · rw [step.regs 6 (by decide),s8.other 6 (by decide),s7.other 6 (by decide),s6.val,bp,pollSp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  · rw [step.regs 2 (by decide),s8.other 2 (by decide),s7.val,bx]
  · rw [step.regs 1 (by decide),s8.val,sz]
  · rw [step.regs 14 (by decide),s8.other 14 (by decide),s7.other 14 (by decide),s6.other 14 (by decide),
        s5.other 14 (by decide),s4.val,proc]
  · rw [step.regs 13 (by decide),s8.other 13 (by decide),s7.other 13 (by decide),s6.other 13 (by decide),
        s5.other 13 (by decide),s4.other 13 (by decide),s3.other 13 (by decide),s2.val,dx]
  · rw [step.regs 15 (by decide),s8.other 15 (by decide),sz]
  · rw [step.regs 5 (by decide),s8.other 5 (by decide),s7.other 5 (by decide),s6.other 5 (by decide),bp]
  · rw [step.regs 12 (by decide),s8.other 12 (by decide),s7.other 12 (by decide),s6.other 12 (by decide),
        s5.other 12 (by decide),s4.other 12 (by decide),s3.other 12 (by decide),s2.other 12 (by decide),
        s1.val,s0.other 1 (by decide),f.regs 1 (by decide) (by decide),keep 1 (by decide)]
  · rw [step.regs 3 (by decide),s8.other 3 (by decide),s7.other 3 (by decide),bx]

theorem sysPoll_return {v : Word} (o : Ordinary r) (h : Reached r k root 0x2088b4)
    (s : reg (stage r k) 4 = pollSp r entry)
    (saved : Words (r.state k).cpu.external (reg (stage r entry) 4 - 48) (readStack r entry ret).tail)
    (low : ret.toNat < 2^32) (ax : reg (stage r k) 0 = v)
    (flow : Flow r entry k P) :
    SyscallResult r entry (k+8) root ret (reg (stage r entry) 4) v P := by
  have a : Changed r k root 0x2088bb 4 (reg (stage r k) 4 + 296) := ioAdd32 o h 296 b2088b4
  have pos : reg (stage r (k+1)) 4 = reg (stage r entry) 4 - 48 := by
    rw [a.val,s,pollSp,BitVec.sub_add_cancel]
  have done := ioRestore o a.dest pos (saved.above (.plain a.below)) low
    b2088bb b2088bc b2088be b2088c0 b2088c2 b2088c4 b2088c5
  rw [a.other 0 (by decide),ax] at done
  exact ioRebase done (flow.trans (.plain a.still))

theorem pollCopyCheck (o : Ordinary r) (h : Reached r k root 0x2086cb) :
    Reached r (k+4) root (if reg (stage r k) 0 = 0 then 0x2086de else 0x2088b4) ∧
    reg (stage r (k+4)) 0 = 0xfffffffffffffff2 ∧
    (∀ j, callee j → reg (stage r (k+4)) j = reg (stage r k) j) ∧ Still r k (k+4) := by
  have a : Changed r k root 0x2086ce 1 (reg (stage r k) 0) :=
    mov64RRStep o h 0x48 0xc1 (by decide) rfl b2086cb
  have b : Changed r (k+1) root 0x2086d5 0 0xfffffffffffffff2 :=
    mov64Imm32Step o a.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff2 b2086ce
  obtain ⟨c,z,_⟩ := test64SelfStep o b.dest 0x48 0xc9 (by decide) rfl rfl b2086d5
  have nz : cc (stage r (k+3)) 5 = decide (reg (stage r k) 0 ≠ 0) := by
    rw [Sched.neBit,Sched.Z,z]
    change (!decide (reg (stage r (k+2)) 1 = 0)) = _
    rw [b.other 1 (by decide),a.val]; exact decide_not.symm
  have e := cond32 o c.dest 5 0x1d6 _ nz b2086d8 (by decide)
  have d := e.dest
  simp only [decide_eq_true_eq,ne_eq,ite_not] at d
  refine ⟨d,(e.regs 0).trans ((c.regs 0).trans b.val),?_,(a.still.trans b.still).trans (c.still.trans e.still)⟩
  intro j hj
  have n0 : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hj
  have n1 : j ≠ 1 := by rintro rfl; exact (by decide : ¬callee 1) hj
  rw [e.regs,c.regs,b.other j n0,a.other j n1]

variable {a : Word} {v : BitVec 32} {mem mem' : Ram}

def pollInc (v : BitVec 32) : Nat := if v = 0 then 0 else 1

private theorem pollReadyAdd (t : Word) (v : BitVec 32) :
    t - (0xffffffffffffffff + num (decide (v.toNat < 1)).toNat) = t + num (pollInc v) := by
  by_cases zero : v = 0
  · subst v
    change t - 0#64 = t + 0#64
    rw [BitVec.sub_zero,BitVec.add_zero]
  · have nz : ¬ v.toNat < 1 := fun lt => zero (BitVec.eq_of_toNat_eq (by change _ = 0; omega))
    rw [decide_eq_false nz,pollInc,ite_eq_right zero,BitVec.sub_eq_add_neg]
    rfl

private theorem pollWritable (b : StackCopy.LocalBuffer mem a 2) : Writable mem a 2 := by
  have hi := b.hi
  have lo := b.lo
  refine ⟨⟨by omega,Nat.le_trans hi (by decide),b.present⟩,?_⟩
  intro j lt hit
  have bd : 0x1600000 ≤ c6iMetalLayout.pageTables.base.toNat := by decide
  have low := Nat.le_trans bd hit.1
  rw [small_add (by omega)] at low
  omega

structure PollCommit (r : KernelRun) (k l : Nat) (root dst : Word) (v : BitVec 32) : Prop where
  dest : Reached r l root (if reg (stage r k) 13 = reg (stage r k) 12 + 1 then 0x20886a else 0x20877c)
  write : memLoad (r.state l).cpu.external dst 16 = v.setWidth 16
  index : reg (stage r l) 12 = reg (stage r k) 12 + 1
  ready : reg (stage r l) 15 = reg (stage r k) 15 + num (pollInc v)
  keep : ∀ j, j ≠ 12 → j ≠ 15 → reg (stage r l) j = reg (stage r k) j
  flow : Flow r k l (RangeMask dst 2)

theorem pollCommit (o : Ordinary r) (h : Reached r k root 0x208760)
    (val : reg (stage r k) 1 = v.setWidth 64) (addr : pollRecord (stage r k) + 6 = a)
    (room : StackCopy.LocalBuffer (r.state k).cpu.external a 2) :
    PollCommit r k (k+6) root a v := by
  have hi := room.hi
  have eq : (AddrMode.sib 5 (some 12) 3 (.d32 0xfffffeb6)).addr (stage r k) 0x208769 = a := by
    rw [←addr,pollRecord,BitVec.add_assoc (reg (stage r k) 5 + _)]
    rfl
  obtain ⟨pc,regs,fl,wr⟩ := ioStore16Rex (P := RangeMask a 2) o h 0x42 (by decide) 1
    (.sib 5 (some 12) 3 (.d32 0xfffffeb6)) (by decide) rfl rfl b208760 eq (pollWritable room) hi
    (fun j lt => by unfold RangeMask; rw [small_add (by omega)]; omega)
  obtain ⟨b,f⟩ := cmp32Imm8Step o pc 0xf9 1 rfl rfl b208769
  have carry : (flags (stage r (k+2))).CF = decide (v.toNat < 1) := by
    rw [f,Refine.cmpSpec_CF]; change decide (((reg (stage r (k+1)) 1).setWidth 32).toNat < 1) = _
    rw [regs,val,lo_of_setWidth64]
  have c := pollSbb o b.dest b20876c
  have d : Changed r (k+3) root 0x208773 12 (reg (stage r (k+3)) 12 + 1) :=
    inc64Step o c.dest 0x49 0xc4 (by decide) rfl rfl b208770
  obtain ⟨e,fe⟩ := cmp64RRStep o d.dest 0x4d 0xe5 (by decide) rfl b208773
  have inc : reg (stage r (k+4)) 12 = reg (stage r k) 12 + 1 := by
    rw [d.val,c.other 12 (by decide),b.regs,regs]
  have z : cc (stage r (k+5)) 4 = (reg (stage r k) 13 == reg (stage r k) 12 + 1) := by
    rw [cc,fe,condHolds_4,cmpSpec_ZF]
    change (reg (stage r (k+4)) 13 == reg (stage r (k+4)) 12) = _
    rw [inc,d.other 13 (by decide),c.other 13 (by decide),b.regs,regs]
  have g := cond32 o e.dest 4 0xee _ z b208776 (by decide)
  have st : Still r (k+1) (k+6) := ((b.still.trans c.still).trans d.still).trans (e.still.trans g.still)
  refine ⟨?_,?_,?_,?_,?_,fl.trans (.plain st)⟩
  · have last := g.dest
    by_cases eq : reg (stage r k) 13 = reg (stage r k) 12 + 1
    · rw [ite_eq_left eq]; rw [beq_iff_eq.mpr eq] at last; exact last
    · rw [ite_eq_right eq]; rw [beq_eq_false_iff_ne.mpr eq] at last; exact last
  · rw [stillMemLoadEq st _ _ hi,memLoad_after_store_self wr hi (by decide) (by decide)]
    change (reg (stage r k) 1).setWidth 16 = _
    rw [val,BitVec.setWidth_setWidth (by decide)]
  · rw [g.regs,e.regs,inc]
  · rw [g.regs,e.regs,d.other 15 (by decide),c.val,carry,b.regs,regs,pollReadyAdd]
  · intro j j12 j15; rw [g.regs,e.regs,d.other j j12,c.other j j15,b.regs,regs]

def pollAt (base : Word) (i : Nat) : Word := base + num (8*i)

def pollItem (m : Ram) (who : Fin 16) (base : Word) (i : Nat) : BitVec 32 :=
  pollValue m who (memLoad m (pollAt base i) 32) (memLoad m (pollAt base i + 4) 16)

def pollCount (f : Nat → BitVec 32) : Nat → Nat
  | 0 => 0
  | i+1 => pollCount f i + pollInc (f i)

def PollStack (base : Word) (n : Nat) (x : Word) : Prop := StackPart base x ∨ RangeMask base (n*8) x

structure PollPrefixWith (r : KernelRun) (k l : Nat) (root sp : Word) (who : Fin 16) (n i : Nat)
    (answers : Nat → BitVec 32) : Prop where
  dest : Reached r l root (if i = n then 0x20886a else 0x20877c)
  ptr : reg (stage r l) 4 = sp
  bp : reg (stage r l) 5 + 0xfffffffffffffeb0 = sp
  proc : reg (stage r l) 14 = Roles.procAddr who
  index : reg (stage r l) 12 = num i
  size : reg (stage r l) 13 = num n
  ready : reg (stage r l) 15 = num (pollCount answers i)
  flow : Flow r k l (PollStack sp n)
  fields : ∀ j < n, ∀ off bits : Nat, off + bits/8 ≤ 6 →
    memLoad (r.state l).cpu.external (pollAt sp j + num off) bits =
    memLoad (r.state k).cpu.external (pollAt sp j + num off) bits
  results : ∀ j < i, memLoad (r.state l).cpu.external (pollAt sp j + 6) 16 =
    (answers j).setWidth 16

abbrev PollPrefix (r : KernelRun) (k l : Nat) (root sp : Word) (who : Fin 16) (n i : Nat) :=
  PollPrefixWith r k l root sp who n i (pollItem (r.state k).cpu.external who sp)

theorem pollTables_of_stack (fl : Flow r k l (PollStack sp n)) (base : 0x1200000 ≤ sp.toNat) :
    PollTables (r.state k).cpu.external (r.state l).cpu.external := by
  intro x _ hi _
  refine fl.frame _ (.inl (by omega)) ?_
  rintro (st | rg)
  · have := st.1; omega
  · have := rg.1; omega

private theorem pollAt_nat {j : Nat} (hi : sp.toNat+n*8 ≤ 0x1600000) (lt : j < n) :
    (pollAt sp j).toNat = sp.toNat + 8*j :=
  small_add (a := sp) (i := 8*j) (by omega)

private theorem pollAt_off {j : Nat} (hi : sp.toNat+n*8 ≤ 0x1600000) (lt : j < n)
    (off : Nat) (bd : off < 8) :
    (pollAt sp j + num off).toNat = sp.toNat + 8*j + off := by
  have eq := pollAt_nat hi lt
  rw [num,small_add (a := pollAt sp j) (i := off) (by omega),eq]

theorem pollNoNet {slot : Fin 16} (eq : PollTables mem mem') (deny : PollDeniedAt mem slot) :
    PollDeniedAt mem' slot := by
  rcases deny with hp | disabled
  · exact .inl hp
  · have bd : 0x20d000 ≤ (Roles.procAddr slot + 0x2c0).toNat ∧
        (Roles.procAddr slot + 0x2c0).toNat + 4 ≤ 0x222ae0 :=
      (by decide : ∀ s : Fin 16, 0x20d000 ≤ (Roles.procAddr s + 0x2c0).toNat ∧
        (Roles.procAddr s + 0x2c0).toNat + 4 ≤ 0x222ae0) slot
    have p := Dispatch.procAddr_val slot
    have off : (Roles.procAddr slot+0x2c0).toNat = (Roles.procAddr slot).toNat+0x2c0 :=
      (by decide : ∀ s : Fin 16, (Roles.procAddr s+0x2c0).toNat = (Roles.procAddr s).toNat+0x2c0) slot
    exact .inr ((eq.field slot (by omega) (by omega) (by omega)).trans disabled)

theorem pollRecord_eq {s : Cpu} {i : Nat} (bp : reg s 5 + 0xfffffffffffffeb0 = sp)
    (index : reg s 12 = num i) (lt : i < 32) : pollRecord s = pollAt sp i := by
  have shift : num i <<< 3 = num (8*i) := by
    apply BitVec.eq_of_toNat_eq
    unfold num
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [pollRecord,index,shift,pollAt,←bp,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm (num (8*i))]

private theorem pollOther {i j off bits : Nat}
    (hi : sp.toNat+n*8 ≤ 0x1600000) (li : i < n) (lj : j < n)
    (fl : Flow r k l (fun x => StackPart sp x ∨ RangeMask (pollAt sp i+6) 2 x))
    (bound : off < 8) (endAt : off + bits/8 ≤ 8) (sep : off + bits/8 ≤ 6 ∨ j < i) :
    memLoad (r.state l).cpu.external (pollAt sp j + num off) bits =
      memLoad (r.state k).cpu.external (pollAt sp j + num off) bits := by
  have eq := pollAt_off hi lj off (by omega)
  have addr : (pollAt sp i+6).toNat = sp.toNat+8*i+6 := pollAt_off hi li 6 (by decide)
  apply flowMemLoadEq fl _ _ (by omega)
  intro t ht hit
  have x := small_add (a := pollAt sp j + num off) (i := t) (by omega)
  rcases hit with st | rg
  · have := st.2; omega
  · unfold RangeMask at rg; omega

def PollAllowed (mem : Ram) (who : Fin 16) (base : Word) (n : Nat) : Prop :=
  ∀ i < n, memLoad mem (pollAt base i) 32 = 0x400 → PollDeniedAt mem who

variable {i : Nat}

theorem pollCommitOne {answers : Nat → BitVec 32} {u : Nat} (o : Ordinary r)
    (pre : PollPrefixWith r k l root sp who n i answers) (lt : i < n) (cap : n ≤ 32)
    (area : StackCopy.LocalBuffer (r.state k).cpu.external sp (n*8))
    (res : PollOne r l u root (answers i)) :
    PollPrefixWith r k (u+6) root sp who n (i+1) answers := by
  have hi := area.hi
  have cur := area.move pre.flow
  have fl := res.flow
  rw [pre.ptr] at fl
  have ix := (res.keep 12 (by decide) (by decide) (by decide) (by decide)).trans pre.index
  have bp : reg (stage r u) 5 + 0xfffffffffffffeb0 = sp := by
    rw [res.keep 5 (by decide) (by decide) (by decide) (by decide),pre.bp]
  have dest := pollRecord_eq bp ix (by omega)
  have ad : sp + num (8*i+6) = pollAt sp i + 6 := by
    rw [pollAt,←num_add,←BitVec.add_assoc]; rfl
  have b := pollCommit o res.dest res.val (a := pollAt sp i+6) (by rw [dest])
    ((cur.part (8*i+6) 2 (by omega) ad).move fl)
  have tail := fl.join b.flow
  have pos : (pollAt sp i+6).toNat = sp.toNat+8*i+6 := pollAt_off hi lt 6 (by decide)
  have total := pre.flow.trans (tail.allow (Q := PollStack sp n) (fun x hit => hit.imp_right (fun sub => by
    unfold RangeMask at sub ⊢; omega)))
  have keep (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j2 : j ≠ 2) (j3 : j ≠ 3)
      (j12 : j ≠ 12) (j15 : j ≠ 15) : reg (stage r (u+6)) j = reg (stage r l) j :=
    (b.keep j j12 j15).trans (res.keep j j0 j1 j2 j3)
  have count := (res.keep 13 (by decide) (by decide) (by decide) (by decide)).trans pre.size
  refine ⟨?_,?_,?_,?_,?_,?_,?_,total,?_,?_⟩
  · have jmp := b.dest
    rw [count,ix,num_inc] at jmp
    by_cases last : i+1 = n
    · rw [ite_eq_left last]; rw [last,ite_eq_left rfl] at jmp; exact jmp
    · have ne : num n ≠ num (i+1) := by
        intro same
        have val := congrArg BitVec.toNat same
        simp only [num,BitVec.toNat_ofNat] at val
        rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at val; omega
      rw [ite_eq_right last]; rw [ite_eq_right ne] at jmp; exact jmp
  · rw [keep 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),pre.ptr]
  · rw [b.keep 5 (by decide) (by decide),bp]
  · rw [keep 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),pre.proc]
  · rw [b.index,ix,num_inc]
  · rw [b.keep 13 (by decide) (by decide),count]
  · rw [b.ready,res.keep 15 (by decide) (by decide) (by decide) (by decide),pre.ready,pollCount,num_add]
  · intro j lj off bits le
    exact (pollOther hi lt lj tail (by omega) (by omega) (.inl le)).trans (pre.fields j lj off bits le)
  · intro j lj
    by_cases same : j = i
    · subst j; exact b.write
    exact (pollOther (off := 6) (bits := 16) hi lt (j := j) (by omega) tail (by decide) (by decide)
      (.inr (by omega))).trans (pre.results j (by omega))

theorem pollLoop_step (o : Ordinary r) (pre : PollPrefix r k l root sp who n i) (lt : i < n) (cap : n ≤ 32)
    (area : StackCopy.LocalBuffer (r.state k).cpu.external sp (n*8))
    (live : LiveTables (r.state k).cpu.external)
    (links : PollLinks (r.state k).cpu.external) (deny : PollAllowed (r.state k).cpu.external who sp n) :
    ∃ m, PollPrefix r k m root sp who n (i+1) := by
  have base := area.lo
  have cur := area.move pre.flow
  have pc := pre.dest
  rw [ite_eq_right (Nat.ne_of_lt lt)] at pc
  have atI := pollRecord_eq pre.bp pre.index (by omega)
  have eq := pollTables_of_stack pre.flow base
  have slot := (cur.part (8*i) 8 (by omega) (a := pollAt sp i) rfl).cell
  have fdEq : memLoad (r.state l).cpu.external (pollRecord (stage r l)) 32 =
      memLoad (r.state k).cpu.external (pollAt sp i) 32 := by
    rw [atI]
    have same := pre.fields i lt 0 32 (by decide)
    change memLoad _ (_ + 0#64) 32 = memLoad _ (_ + 0#64) 32 at same
    rw [BitVec.add_zero] at same; exact same
  have evEq : memLoad (r.state l).cpu.external (pollRecord (stage r l)+4) 16 =
      memLoad (r.state k).cpu.external (pollAt sp i+4) 16 := by
    rw [atI]; exact pre.fields i lt 4 16 (by decide)
  obtain ⟨u,res⟩ := pollOne o pc pre.proc (by rw [atI]; exact slot) (live.flow pre.flow) (eq.links links)
    (fun net => pollNoNet eq (deny i lt (fdEq.symm.trans net)))
  rw [fdEq,evEq,eq.value] at res
  let v := pollItem (r.state k).cpu.external who sp i
  change PollOne r l u root v at res
  exact ⟨u+6,pollCommitOne (answers := pollItem (r.state k).cpu.external who sp) o pre lt cap area res⟩

theorem sysPoll_loop (o : Ordinary r) (h : Reached r k root 0x20877c)
    (ptr : reg (stage r k) 4 = sp) (bp : reg (stage r k) 5 + 0xfffffffffffffeb0 = sp)
    (proc : reg (stage r k) 14 = Roles.procAddr who)
    (idx : reg (stage r k) 12 = 0) (size : reg (stage r k) 13 = num n)
    (rd : reg (stage r k) 15 = 0) (pos : 0 < n) (cap : n ≤ 32)
    (area : StackCopy.LocalBuffer (r.state k).cpu.external sp (n*8))
    (live : LiveTables (r.state k).cpu.external)
    (links : PollLinks (r.state k).cpu.external) (deny : PollAllowed (r.state k).cpu.external who sp n) :
    ∃ m, PollPrefix r k m root sp who n n := by
  have walk (i : Nat) (le : i ≤ n) : ∃ m, PollPrefix r k m root sp who n i := by
    induction i with
    | zero =>
      exact ⟨k,by rw [ite_eq_right (Nat.ne_of_lt pos)]; exact h,ptr,bp,proc,idx,size,rd,.refl,
        fun _ _ _ _ _ => rfl,fun _ bad => False.elim (Nat.not_lt_zero _ bad)⟩
    | succ i ih =>
      obtain ⟨_,pre⟩ := ih (by omega)
      exact pollLoop_step o pre le cap area live links deny
  exact walk n (Nat.le_refl _)

end JobChannel.HTTPS.Agent.Low
