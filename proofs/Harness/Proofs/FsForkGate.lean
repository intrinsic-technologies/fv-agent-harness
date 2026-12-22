import Harness.Proofs.NetAuthGate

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
namespace Dispatch
open Channel
open Sched (M D R Slot)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Trap (mov64Imm32Step pushImm8Step)

variable {r : KernelRun} {k l u depth : Nat}
variable {root ret sp p q pc nr a b c v : Word} {slot : Slot}
variable {P : Word → Prop}

open AuthBytes

theorem fsLeaf (o : Ordinary r) (e : Entering r k root pc ret depth)
    (h : Block r k (k+2) root q)
    (mv : Slice q [0x48, 0xc7, 0xc0, 0xf3, 0xff, 0xff, 0xff]) (last : Slice (q+7) [0xc3]) :
    SyscallResult r k (k+4) root ret (R r k 4) 0xfffffffffffffff3 (fun _ => False) := by
  have s : Changed r (k+2) root (q+7) 0 0xfffffffffffffff3 :=
    mov64Imm32Step o h.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff3 mv
  have st := h.still.trans s.still
  have t := leave o s.dest ((s.other 4 (by decide)).trans (h.regs 4))
    (e.stack.words.first.move st.frame) e.low last
  exact ⟨t.dest, t.val, (t.other 0 (by decide)).trans s.val,
    fun j hj h4 => (t.other j h4).trans ((s.other j (noRax hj)).trans (h.regs j)),
    .plain (st.trans t.still)⟩

theorem sys_open_deny (o : Ordinary r) (e : Entering r k root 0x203c70 ret depth)
    (arg : R r k 7 = p) (hp : ProcPtr p) (mem : ProcMem (M r k))
    (zero : D r k (p+0x2c4) 32 = 0) :
    SyscallResult r k (k+4) root ret (R r k 4) 0xfffffffffffffff3 (fun _ => False) := by
  obtain ⟨s, test⟩ := checkZero o e.dest arg 0x2c4 (by decide) b203c70
    (mem.field (off := 0x2c4) hp (by decide)) zero
  have t := cond32 o s.dest 4 0xd0 true test b203c77 (by decide)
  exact fsLeaf (q := 0x203d4d) o e (blockPair s t) b203d4d b203d54

theorem sys_stat_deny (o : Ordinary r) (e : Entering r k root 0x204250 ret depth)
    (arg : R r k 7 = p) (hp : ProcPtr p) (mem : ProcMem (M r k))
    (zero : D r k (p+0x2c4) 32 = 0) :
    SyscallResult r k (k+4) root ret (R r k 4) 0xfffffffffffffff3 (fun _ => False) := by
  obtain ⟨s, test⟩ := checkZero o e.dest arg 0x2c4 (by decide) b204250
    (mem.field (off := 0x2c4) hp (by decide)) zero
  have t := cond8 o s.dest 4 0x79 true test b204257 (by decide)
  exact fsLeaf (q := 0x2042d2) o e (blockPair s t) b2042d2 b2042d9

theorem sys_chmod_deny (o : Ordinary r) (e : Entering r k root 0x204310 ret depth)
    (arg : R r k 7 = p) (hp : ProcPtr p) (mem : ProcMem (M r k))
    (zero : D r k (p+0x2c4) 32 = 0) :
    SyscallResult r k (k+4) root ret (R r k 4) 0xfffffffffffffff3 (fun _ => False) := by
  obtain ⟨s, test⟩ := checkZero o e.dest arg 0x2c4 (by decide) b204310
    (mem.field (off := 0x2c4) hp (by decide)) zero
  have t := cond8 o s.dest 4 0x37 true test b204317 (by decide)
  exact fsLeaf (q := 0x204350) o e (blockPair s t) b204350 b204357

theorem sys_getdents64_deny (o : Ordinary r) (e : Entering r k root 0x2043b0 ret depth)
    (arg : R r k 7 = p) (hp : ProcPtr p) (mem : ProcMem (M r k))
    (zero : D r k (p+0x2c4) 32 = 0) :
    SyscallResult r k (k+4) root ret (R r k 4) 0xfffffffffffffff3 (fun _ => False) := by
  obtain ⟨s, test⟩ := checkZero o e.dest arg 0x2c4 (by decide) b2043b0
    (mem.field (off := 0x2c4) hp (by decide)) zero
  have t := cond32 o s.dest 4 0x1d8 true test b2043b7 (by decide)
  exact fsLeaf (q := 0x204595) o e (blockPair s t) b204595 b20459c

theorem sys_mkdir_deny (o : Ordinary r) (e : Entering r k root 0x2045f0 ret depth)
    (arg : R r k 7 = p) (hp : ProcPtr p) (mem : ProcMem (M r k))
    (zero : D r k (p+0x2c4) 32 = 0) :
    SyscallResult r k (k+4) root ret (R r k 4) 0xfffffffffffffff3 (fun _ => False) := by
  obtain ⟨s, test⟩ := checkZero o e.dest arg 0x2c4 (by decide) b2045f0
    (mem.field (off := 0x2c4) hp (by decide)) zero
  have t := cond8 o s.dest 4 0x43 true test b2045f7 (by decide)
  exact fsLeaf (q := 0x20463c) o e (blockPair s t) b20463c b204643

theorem sys_rmdir_deny (o : Ordinary r) (e : Entering r k root 0x2047c0 ret depth)
    (arg : R r k 7 = p) (hp : ProcPtr p) (mem : ProcMem (M r k))
    (zero : D r k (p+0x2c4) 32 = 0) :
    SyscallResult r k (k+4) root ret (R r k 4) 0xfffffffffffffff3 (fun _ => False) := by
  obtain ⟨s, test⟩ := checkZero o e.dest arg 0x2c4 (by decide) b2047c0
    (mem.field (off := 0x2c4) hp (by decide)) zero
  have t := cond8 o s.dest 4 0x2d true test b2047c7 (by decide)
  exact fsLeaf (q := 0x2047f6) o e (blockPair s t) b2047f6 b2047fd

theorem sys_unlink_deny (o : Ordinary r) (e : Entering r k root 0x204960 ret depth)
    (arg : R r k 7 = p) (hp : ProcPtr p) (mem : ProcMem (M r k))
    (zero : D r k (p+0x2c4) 32 = 0) :
    SyscallResult r k (k+4) root ret (R r k 4) 0xfffffffffffffff3 (fun _ => False) := by
  obtain ⟨s, test⟩ := checkZero o e.dest arg 0x2c4 (by decide) b204960
    (mem.field (off := 0x2c4) hp (by decide)) zero
  have t := cond8 o s.dest 4 0x2d true test b204967 (by decide)
  exact fsLeaf (q := 0x204996) o e (blockPair s t) b204996 b20499d

theorem sys_rename_deny (o : Ordinary r) (e : Entering r k root 0x204ab0 ret depth)
    (arg : R r k 7 = p) (hp : ProcPtr p) (mem : ProcMem (M r k))
    (zero : D r k (p+0x2c4) 32 = 0) :
    SyscallResult r k (k+4) root ret (R r k 4) 0xfffffffffffffff3 (fun _ => False) := by
  obtain ⟨s, test⟩ := checkZero o e.dest arg 0x2c4 (by decide) b204ab0
    (mem.field (off := 0x2c4) hp (by decide)) zero
  have t := cond8 o s.dest 4 0x62 true test b204ab7 (by decide)
  exact fsLeaf (q := 0x204b1b) o e (blockPair s t) b204b1b b204b22

theorem sys_chdir_deny (o : Ordinary r) (e : Entering r k root 0x204d20 ret depth)
    (arg : R r k 7 = p) (hp : ProcPtr p) (mem : ProcMem (M r k))
    (zero : D r k (p+0x2c4) 32 = 0) :
    SyscallResult r k (k+4) root ret (R r k 4) 0xfffffffffffffff3 (fun _ => False) := by
  obtain ⟨s, test⟩ := checkZero o e.dest arg 0x2c4 (by decide) b204d20
    (mem.field (off := 0x2c4) hp (by decide)) zero
  have t := cond8 o s.dest 4 0x2d true test b204d27 (by decide)
  exact fsLeaf (q := 0x204d56) o e (blockPair s t) b204d56 b204d5d

theorem sys_getcwd_deny (o : Ordinary r) (e : Entering r k root 0x204e80 ret depth)
    (arg : R r k 7 = p) (hp : ProcPtr p) (mem : ProcMem (M r k))
    (zero : D r k (p+0x2c4) 32 = 0) :
    SyscallResult r k (k+4) root ret (R r k 4) 0xfffffffffffffff3 (fun _ => False) := by
  obtain ⟨s, test⟩ := checkZero o e.dest arg 0x2c4 (by decide) b204e80
    (mem.field (off := 0x2c4) hp (by decide)) zero
  have t := cond32 o s.dest 4 0x109 true test b204e87 (by decide)
  exact fsLeaf (q := 0x204f96) o e (blockPair s t) b204f96 b204f9d

theorem sys_fork_deny (o : Ordinary r) (e : Entering r k root 0x2013f0 ret (depth+1))
    (arg : R r k 7 = p) (hp : ProcPtr p) (mem : ProcMem (M r k))
    (zero : D r k (p+0x2c8) 32 = 0) :
    SyscallResult r k (k+4) root ret (R r k 4) 0xffffffffffffffff (SavedBytes (R r k 4) 8) := by
  obtain ⟨s, test⟩ := checkZero o e.dest arg 0x2c8 (by decide) b2013f0
    (mem.field (off := 0x2c8) hp (by decide)) zero
  have h : Block r k (k+2) root 0x2015d4 :=
    blockPair s (cond32 o s.dest 4 0x1d7 true test b2013f7 (by decide))
  have v := setError o h.dest 0xffffffff b2015d4
  have st := h.still.trans v.still
  have rsp := (v.other 4 (by decide)).trans (h.regs 4)
  have t := leave o v.dest rfl (e.stack.still st rsp).words.first e.low b2015db
  exact ⟨t.dest,t.val.trans (congrArg (· + 8) rsp),(t.other 0 (by decide)).trans v.val,
    fun i hi h4 => (t.other i h4).trans ((v.other i (noRax hi)).trans (h.regs i)),
    .plain (st.trans t.still)⟩

theorem sys_execve_deny (o : Ordinary r) (e : Entering r k root 0x201980 ret (depth+6))
    (arg : R r k 7 = p) (hp : ProcPtr p) (mem : ProcMem (M r k))
    (zero : D r k (p+0x2c4) 32 = 0) :
    SyscallResult r k (k+20) root ret (R r k 4) 0xfffffffffffffff3 (StackPart (R r k 4)) := by
  have s1 : Pushed r k root 0x201981 (R r k 4 - 8) (R r k 5) :=
    push o e.dest rfl e.stack.free.fst 0x55 (by unfold PushOpcode; decide) b201980
  have s2 : Changed r (k+1) root 0x201984 5 (R r (k+1) 4) :=
    mov64RRStep o s1.dest 0x48 0xe5 (by decide) rfl b201981
  have st2 := (e.stack.push s1).still s2.still (s2.other 4 (by decide))
  have le2 : (R r (k+2) 4).toNat ≤ (R r k 4).toNat := by
    unfold R; rw [s2.other 4 (by decide), s1.ptr]
    exact sub8_le s1.entry (Nat.le_refl _)
  have f2 := (pushFlow s1 (Nat.le_refl _)).trans (.plain s2.still)
  have s3 : Pushed r (k+2) root 0x201986 (R r (k+2) 4 - 8) (R r (k+2) 15) :=
    pushHi o s2.dest rfl st2.free.fst 0x57 (by unfold PushOpcode; decide) b201984
  have st3 := st2.push s3
  have f3 := f2.trans (pushFlow s3 le2)
  have le3 : (R r (k+3) 4).toNat ≤ (R r k 4).toNat := by
    unfold R; rw [s3.ptr]; exact sub8_le s3.entry le2
  have s4 : Pushed r (k+3) root 0x201988 (R r (k+3) 4 - 8) (R r (k+3) 14) :=
    pushHi o s3.dest rfl st3.free.fst 0x56 (by unfold PushOpcode; decide) b201986
  have st4 := st3.push s4
  have f4 := f3.trans (pushFlow s4 le3)
  have le4 : (R r (k+4) 4).toNat ≤ (R r k 4).toNat := by
    unfold R; rw [s4.ptr]; exact sub8_le s4.entry le3
  have s5 : Pushed r (k+4) root 0x20198a (R r (k+4) 4 - 8) (R r (k+4) 13) :=
    pushHi o s4.dest rfl st4.free.fst 0x55 (by unfold PushOpcode; decide) b201988
  have st5 := st4.push s5
  have f5 := f4.trans (pushFlow s5 le4)
  have le5 : (R r (k+5) 4).toNat ≤ (R r k 4).toNat := by
    unfold R; rw [s5.ptr]; exact sub8_le s5.entry le4
  have s6 : Pushed r (k+5) root 0x20198c (R r (k+5) 4 - 8) (R r (k+5) 12) :=
    pushHi o s5.dest rfl st5.free.fst 0x54 (by unfold PushOpcode; decide) b20198a
  have st6 := st5.push s6
  have f6 := f5.trans (pushFlow s6 le5)
  have le6 : (R r (k+6) 4).toNat ≤ (R r k 4).toNat := by
    unfold R; rw [s6.ptr]; exact sub8_le s6.entry le5
  have s7 : Pushed r (k+6) root 0x20198d (R r (k+6) 4 - 8) (R r (k+6) 3) :=
    push o s6.dest rfl st6.free.fst 0x53 (by unfold PushOpcode; decide) b20198c
  have st7 := st6.push s7
  have f7 := f6.trans (pushFlow s7 le6)
  have s8 := execReserve o s7.dest
  have f8 := f7.trans (.plain s8.still)
  have arg8 : R r (k+8) 7 = p := by
    unfold R at *
    rw [s8.other 7 (by decide), s7.regs 7 (by decide), s6.regs 7 (by decide),
      s5.regs 7 (by decide), s4.regs 7 (by decide), s3.regs 7 (by decide),
      s2.other 7 (by decide), s1.regs 7 (by decide), arg]
  obtain ⟨s9, test⟩ := checkZero o s8.dest arg8 0x2c4 (by decide) b201991
    ((mem.flow f8).field (off := 0x2c4) hp (by decide))
    ((fieldRead (off := 0x2c4) (n := 32) f8 hp (by decide)).trans zero)
  have s10 : Retained r (k+9) root 0x201ac7 :=
    cond32 o s9.dest 4 0x129 true test b201998 (by decide)
  have s11 : Changed r (k+10) root 0x201ace 15 0xfffffffffffffff3 :=
    mov64Imm32Step o s10.dest 0x49 0xc7 (by decide) rfl rfl 0xfffffff3 b201ac7
  have s12 : Changed r (k+11) root 0x201ad1 0 (R r (k+11) 15) :=
    mov64RRStep o s11.dest 0x4c 0xf8 (by decide) rfl b201ace
  have s13 : Changed r (k+12) root 0x201ad5 4 (R r (k+12) 4 + 72) :=
    add64Imm8Step o s12.dest 0x48 0xc4 0x48 (by decide) rfl rfl b201ad1
  have middle := s8.still.trans (s9.still.trans (s10.still.trans
    (s11.still.trans (s12.still.trans s13.still))))
  have rsp : R r (k+13) 4 = R r (k+7) 4 := by
    refine s13.val.trans ?_
    unfold R
    rw [s12.other 4 (by decide), s11.other 4 (by decide), s10.regs, s9.regs, s8.val]
    exact BitVec.sub_add_cancel _ _
  have w13 := (st7.still middle rsp).words
  have s14 : Popped r (k+13) root 0x201ad6 _ 3 (R r (k+6) 3) :=
    pop o s13.dest rfl w13.first 0x5b (by unfold PopOpcode; decide) (by decide) b201ad5
  have w14 := w13.shift s14.below
  have s15 : Popped r (k+14) root 0x201ad8 _ 12 (R r (k+5) 12) :=
    popHi o s14.dest s14.ptr w14.first 0x5c (by unfold PopOpcode; decide) (by decide) b201ad6
  have w15 := w14.shift s15.below
  have s16 : Popped r (k+15) root 0x201ada _ 13 (R r (k+4) 13) :=
    popHi o s15.dest s15.ptr w15.first 0x5d (by unfold PopOpcode; decide) (by decide) b201ad8
  have w16 := w15.shift s16.below
  have s17 : Popped r (k+16) root 0x201adc _ 14 (R r (k+3) 14) :=
    popHi o s16.dest s16.ptr w16.first 0x5e (by unfold PopOpcode; decide) (by decide) b201ada
  have w17 := w16.shift s17.below
  have s18 : Popped r (k+17) root 0x201ade _ 15 (R r (k+2) 15) :=
    popHi o s17.dest s17.ptr w17.first 0x5f (by unfold PopOpcode; decide) (by decide) b201adc
  have w18 := w17.shift s18.below
  have s19 : Popped r (k+18) root 0x201adf _ 5 (R r k 5) :=
    pop o s18.dest s18.ptr w18.first 0x5d (by unfold PopOpcode; decide) (by decide) b201ade
  have w19 := w18.shift s19.below
  have s20 := leave o s19.dest s19.ptr w19.first e.low b201adf
  have rest := s14.still.trans (s15.still.trans (s16.still.trans (s17.still.trans
    (s18.still.trans (s19.still.trans s20.still)))))
  refine ⟨s20.dest, s20.val.trans ?_, ?_, ?_, f7.trans (.plain (middle.trans rest))⟩
  · unfold R at rsp ⊢
    rw [rsp, s7.ptr]
    simp only [R, s6.ptr, s5.ptr, s4.ptr, s3.ptr, s2.other 4 (by decide), s1.ptr, BitVec.sub_add_cancel]
  · rw [s20.other 0 (by decide), s19.regs 0 (by decide) (by decide), s18.regs 0 (by decide) (by decide),
      s17.regs 0 (by decide) (by decide), s16.regs 0 (by decide) (by decide),
      s15.regs 0 (by decide) (by decide), s14.regs 0 (by decide) (by decide),
      s13.other 0 (by decide), s12.val]
    exact s11.val
  · intro j hj h4
    rw [callee_saved_mem] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [R, s20.other 3 (by decide),
        s19.regs 3 (by decide) (by decide),
        s18.regs 3 (by decide) (by decide),
        s17.regs 3 (by decide) (by decide),
        s16.regs 3 (by decide) (by decide),
        s15.regs 3 (by decide) (by decide),
        s14.val,
        s6.regs 3 (by decide),
        s5.regs 3 (by decide),
        s4.regs 3 (by decide),
        s3.regs 3 (by decide),
        s2.other 3 (by decide),
        s1.regs 3 (by decide)]
    · exact absurd rfl h4
    · simp only [R, s20.other 5 (by decide),
        s19.val]
    · simp only [R, s20.other 12 (by decide),
        s19.regs 12 (by decide) (by decide),
        s18.regs 12 (by decide) (by decide),
        s17.regs 12 (by decide) (by decide),
        s16.regs 12 (by decide) (by decide),
        s15.val,
        s5.regs 12 (by decide),
        s4.regs 12 (by decide),
        s3.regs 12 (by decide),
        s2.other 12 (by decide),
        s1.regs 12 (by decide)]
    · simp only [R, s20.other 13 (by decide),
        s19.regs 13 (by decide) (by decide),
        s18.regs 13 (by decide) (by decide),
        s17.regs 13 (by decide) (by decide),
        s16.val,
        s4.regs 13 (by decide),
        s3.regs 13 (by decide),
        s2.other 13 (by decide),
        s1.regs 13 (by decide)]
    · simp only [R, s20.other 14 (by decide),
        s19.regs 14 (by decide) (by decide),
        s18.regs 14 (by decide) (by decide),
        s17.val,
        s3.regs 14 (by decide),
        s2.other 14 (by decide),
        s1.regs 14 (by decide)]
    · simp only [R, s20.other 15 (by decide),
        s19.regs 15 (by decide) (by decide),
        s18.val,
        s2.other 15 (by decide),
        s1.regs 15 (by decide)]

theorem route_open (o : Ordinary r) (e : Call r k root ret p 4 depth) :
    Tail r k (k+21) root ret p 0x203c70 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082bb) o n10 8 7 0x45 false b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208340) o n12 3 7 0x7f true b2082bb b2082bf
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x20834a) o n14 5 7 0x9e false b208340 b208344
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x208354) o n16 4 5 0x10a false b20834a b20834e
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffb916 b208354 b208355 (by decide) (by decide)

theorem route_stat8 (o : Ordinary r) (e : Call r k root ret p 8 depth) :
    Tail r k (k+23) root ret p 0x204250 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082bb) o n10 8 7 0x45 false b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208340) o n12 3 7 0x7f true b2082bb b2082bf
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2083e8) o n14 5 7 0x9e true b208340 b208344
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x2083f2) o n16 7 4 0xee false b2083e8 b2083ec
    (by decide +kernel) (by decide) (by decide)
  have n20 := cmpBranch8 (q := 0x20843e) o n18 6 5 0x46 true b2083f2 b2083f6
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n20.toFramed n20.args 0xffffbe0c b20843e b20843f (by decide) (by decide)

theorem route_stat9 (o : Ordinary r) (e : Call r k root ret p 9 depth) :
    Tail r k (k+21) root ret p 0x204250 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208300) o n10 8 7 0x45 true b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208306) o n12 12 7 0x6e false b208300 b208304
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x208310) o n14 10 7 0xb8 false b208306 b20830a
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x20843e) o n16 9 4 0x124 true b208310 b208314
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffbe0c b20843e b20843f (by decide) (by decide)

theorem route_chmod (o : Ordinary r) (e : Call r k root ret p 10 depth) :
    Tail r k (k+21) root ret p 0x204310 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208300) o n10 8 7 0x45 true b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208306) o n12 12 7 0x6e false b208300 b208304
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x208310) o n14 10 7 0xb8 false b208306 b20830a
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x20831a) o n16 9 4 0x124 false b208310 b208314
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffbff0 b20831a b20831b (by decide) (by decide)

theorem route_getdents64 (o : Ordinary r) (e : Call r k root ret p 11 depth) :
    Tail r k (k+21) root ret p 0x2043b0 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208300) o n10 8 7 0x45 true b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208306) o n12 12 7 0x6e false b208300 b208304
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2083c8) o n14 10 7 0xb8 true b208306 b20830a
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x2083d2) o n16 11 5 0xb0 false b2083c8 b2083cc
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffbfd8 b2083d2 b2083d3 (by decide) (by decide)

theorem route_mkdir (o : Ordinary r) (e : Call r k root ret p 12 depth) :
    Tail r k (k+21) root ret p 0x2045f0 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208300) o n10 8 7 0x45 true b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208306) o n12 12 7 0x6e false b208300 b208304
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x2083c8) o n14 10 7 0xb8 true b208306 b20830a
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x208482) o n16 11 5 0xb0 true b2083c8 b2083cc
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffc168 b208482 b208483 (by decide) (by decide)

theorem route_rmdir (o : Ordinary r) (e : Call r k root ret p 13 depth) :
    Tail r k (k+21) root ret p 0x2047c0 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208300) o n10 8 7 0x45 true b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208374) o n12 12 7 0x6e true b208300 b208304
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x20837e) o n14 14 7 0x9a false b208374 b208378
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x208388) o n16 13 5 0xe2 false b20837e b208382
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffc432 b208388 b208389 (by decide) (by decide)

theorem route_unlink (o : Ordinary r) (e : Call r k root ret p 14 depth) :
    Tail r k (k+21) root ret p 0x204960 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208300) o n10 8 7 0x45 true b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208374) o n12 12 7 0x6e true b208300 b208304
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x20837e) o n14 14 7 0x9a false b208374 b208378
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x20846a) o n16 13 5 0xe2 true b20837e b208382
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffc4f0 b20846a b20846b (by decide) (by decide)

theorem route_rename (o : Ordinary r) (e : Call r k root ret p 15 depth) :
    Tail r k (k+23) root ret p 0x204ab0 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208300) o n10 8 7 0x45 true b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208374) o n12 12 7 0x6e true b208300 b208304
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x208418) o n14 14 7 0x9a true b208374 b208378
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x208422) o n16 16 4 0xca false b208418 b20841c
    (by decide +kernel) (by decide) (by decide)
  have n20 := cmpBranch32 (q := 0x20842c) o n18 15 5 0xcc false b208422 b208426
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n20.toFramed n20.args 0xffffc67e b20842c b20842d (by decide) (by decide)

theorem route_chdir (o : Ordinary r) (e : Call r k root ret p 16 depth) :
    Tail r k (k+21) root ret p 0x204d20 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208300) o n10 8 7 0x45 true b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208374) o n12 12 7 0x6e true b208300 b208304
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x208418) o n14 14 7 0x9a true b208374 b208378
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x2084ec) o n16 16 4 0xca true b208418 b20841c
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffffc82e b2084ec b2084ed (by decide) (by decide)

theorem route_getcwd (o : Ordinary r) (e : Call r k root ret p 17 depth) :
    Tail r k (k+23) root ret p 0x204e80 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082b5) o n8 17 7 0x25 false b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208300) o n10 8 7 0x45 true b2082b5 b2082b9
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x208374) o n12 12 7 0x6e true b208300 b208304
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x208418) o n14 14 7 0x9a true b208374 b208378
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x208422) o n16 16 4 0xca false b208418 b20841c
    (by decide +kernel) (by decide) (by decide)
  have n20 := cmpBranch32 (q := 0x2084f8) o n18 15 5 0xcc true b208422 b208426
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n20.toFramed n20.args 0xffffc982 b2084f8 b2084f9 (by decide) (by decide)

theorem route_fork (o : Ordinary r) (e : Call r k root ret p 22 depth) :
    Tail r k (k+21) root ret p 0x2013f0 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082e0) o n10 26 7 0x40 false b2082da b2082de
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x20835a) o n12 21 7 0x74 true b2082e0 b2082e4
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x208364) o n14 23 7 0x9a false b20835a b20835e
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x20836e) o n16 22 5 0xf6 false b208364 b208368
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffff907c b20836e b20836f (by decide) (by decide)

theorem route_execve (o : Ordinary r) (e : Call r k root ret p 23 depth) :
    Tail r k (k+21) root ret p 0x201980 depth 8 := by
  have n8 := startTree o e (by decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x2082e0) o n10 26 7 0x40 false b2082da b2082de
    (by decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x20835a) o n12 21 7 0x74 true b2082e0 b2082e4
    (by decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x208364) o n14 23 7 0x9a false b20835a b20835e
    (by decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch32 (q := 0x208464) o n16 22 5 0xf6 true b208364 b208368
    (by decide +kernel) (by decide) (by decide)
  exact finishTail o e n18.toFramed n18.args 0xffff9516 b208464 b208465 (by decide) (by decide)

theorem Tail.compose {size : Nat} {Q : Word → Prop}
    (t : Tail r k l root ret p pc depth size)
    (s : SyscallResult r l u root ret (R r l 4) v P)
    (pre : ∀ x, SavedBytes (R r k 4) size x → Q x) (post : ∀ x, P x → Q x) :
    SyscallResult r k u root ret (R r k 4) v Q :=
  ⟨s.dest, s.rsp.trans (congrArg (· + 8) t.rsp), s.rax,
   fun i hi h4 => (s.callee i hi h4).trans (t.saved i hi),
   (t.flow.allow pre).trans (s.flow.allow post)⟩

theorem Tail.readFlag {off : Nat} (t : Tail r k l root ret p pc depth 8)
    (hp : ProcPtr p) (bd : off + 4 ≤ 0x2cc) :
    D r l (p + num off) 32 = D r k (p + num off) 32 :=
  fieldRead (t.flow.allow fun _ h => h.1) hp bd

def FsNr (nr : Word) : Prop :=
  nr = 4 ∨ nr = 8 ∨ nr = 9 ∨ nr = 10 ∨ nr = 11 ∨ nr = 12 ∨ nr = 13 ∨
  nr = 14 ∨ nr = 15 ∨ nr = 16 ∨ nr = 17 ∨ nr = 23

theorem doSyscall_fs_deny (o : Ordinary r) (e : Call r k root ret p nr (depth+4))
    (hn : FsNr nr) (zero : D r k (p+0x2c4) 32 = 0) :
    ∃ l, (l = k+25 ∨ l = k+27 ∨ l = k+41) ∧
      SyscallResult r k l root ret (R r k 4) 0xfffffffffffffff3 (StackPart (R r k 4)) := by
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have t := route_open o e
    have s := sys_open_deny o t.entry t.args.proc e.ptr (e.mem.flow t.flow)
      ((t.readFlag (off := 0x2c4) e.ptr (by decide)).trans zero)
    exact ⟨_, .inl rfl, t.compose s (fun _ h => h.1) (fun _ h => h.elim)⟩
  · have t := route_stat8 o e
    have s := sys_stat_deny o t.entry t.args.proc e.ptr (e.mem.flow t.flow)
      ((t.readFlag (off := 0x2c4) e.ptr (by decide)).trans zero)
    exact ⟨_, .inr (.inl rfl), t.compose s (fun _ h => h.1) (fun _ h => h.elim)⟩
  · have t := route_stat9 o e
    have s := sys_stat_deny o t.entry t.args.proc e.ptr (e.mem.flow t.flow)
      ((t.readFlag (off := 0x2c4) e.ptr (by decide)).trans zero)
    exact ⟨_, .inl rfl, t.compose s (fun _ h => h.1) (fun _ h => h.elim)⟩
  · have t := route_chmod o e
    have s := sys_chmod_deny o t.entry t.args.proc e.ptr (e.mem.flow t.flow)
      ((t.readFlag (off := 0x2c4) e.ptr (by decide)).trans zero)
    exact ⟨_, .inl rfl, t.compose s (fun _ h => h.1) (fun _ h => h.elim)⟩
  · have t := route_getdents64 o e
    have s := sys_getdents64_deny o t.entry t.args.proc e.ptr (e.mem.flow t.flow)
      ((t.readFlag (off := 0x2c4) e.ptr (by decide)).trans zero)
    exact ⟨_, .inl rfl, t.compose s (fun _ h => h.1) (fun _ h => h.elim)⟩
  · have t := route_mkdir o e
    have s := sys_mkdir_deny o t.entry t.args.proc e.ptr (e.mem.flow t.flow)
      ((t.readFlag (off := 0x2c4) e.ptr (by decide)).trans zero)
    exact ⟨_, .inl rfl, t.compose s (fun _ h => h.1) (fun _ h => h.elim)⟩
  · have t := route_rmdir o e
    have s := sys_rmdir_deny o t.entry t.args.proc e.ptr (e.mem.flow t.flow)
      ((t.readFlag (off := 0x2c4) e.ptr (by decide)).trans zero)
    exact ⟨_, .inl rfl, t.compose s (fun _ h => h.1) (fun _ h => h.elim)⟩
  · have t := route_unlink o e
    have s := sys_unlink_deny o t.entry t.args.proc e.ptr (e.mem.flow t.flow)
      ((t.readFlag (off := 0x2c4) e.ptr (by decide)).trans zero)
    exact ⟨_, .inl rfl, t.compose s (fun _ h => h.1) (fun _ h => h.elim)⟩
  · have t := route_rename o e
    have s := sys_rename_deny o t.entry t.args.proc e.ptr (e.mem.flow t.flow)
      ((t.readFlag (off := 0x2c4) e.ptr (by decide)).trans zero)
    exact ⟨_, .inr (.inl rfl), t.compose s (fun _ h => h.1) (fun _ h => h.elim)⟩
  · have t := route_chdir o e
    have s := sys_chdir_deny o t.entry t.args.proc e.ptr (e.mem.flow t.flow)
      ((t.readFlag (off := 0x2c4) e.ptr (by decide)).trans zero)
    exact ⟨_, .inl rfl, t.compose s (fun _ h => h.1) (fun _ h => h.elim)⟩
  · have t := route_getcwd o e
    have s := sys_getcwd_deny o t.entry t.args.proc e.ptr (e.mem.flow t.flow)
      ((t.readFlag (off := 0x2c4) e.ptr (by decide)).trans zero)
    exact ⟨_, .inr (.inl rfl), t.compose s (fun _ h => h.1) (fun _ h => h.elim)⟩
  · have t := route_execve o e
    have s := sys_execve_deny o t.entry t.args.proc e.ptr (e.mem.flow t.flow)
      ((t.readFlag (off := 0x2c4) e.ptr (by decide)).trans zero)
    exact ⟨_, .inr (.inr rfl), t.compose s (fun _ h => h.1) (fun _ h => t.rsp ▸ h)⟩

theorem doSyscall_fork_deny (o : Ordinary r) (e : Call r k root ret p 22 depth)
    (zero : D r k (p+0x2c8) 32 = 0) :
    SyscallResult r k (k+25) root ret (R r k 4) 0xffffffffffffffff (SavedBytes (R r k 4) 8) := by
  have t := route_fork o e
  have s := sys_fork_deny o t.entry t.args.proc e.ptr (e.mem.flow t.flow)
    ((t.readFlag (off := 0x2c8) e.ptr (by decide)).trans zero)
  exact t.compose s (fun _ h => h) (fun _ h => t.rsp ▸ h)

end Dispatch
end JobChannel.HTTPS.Agent.Low
