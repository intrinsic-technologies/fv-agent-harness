import Harness.Proofs.AuthOps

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

structure Call (r : KernelRun) (k : Nat) (root ret p nr : Word) (depth : Nat) : Prop where
  entry : Entering r k root 0x208280 ret (depth+2)
  arg : R r k 7 = p
  ptr : ProcPtr p
  mem : ProcMem (M r k)
  number : D r k (p + 0x270) 64 = nr

structure Args (r : KernelRun) (k : Nat) (p a b c : Word) : Prop where
  proc : R r k 7 = p
  first : R r k 6 = a
  second : R r k 2 = b
  third : R r k 1 = c

def Inputs (r : KernelRun) (k l : Nat) (p : Word) : Prop :=
  Args r l p (D r k (p + 0x248) 64) (D r k (p + 0x250) 64) (D r k (p + 0x258) 64)

structure Tail (r : KernelRun) (k l : Nat) (root ret p pc : Word) (depth size : Nat) : Prop where
  entry : Entering r l root pc ret (depth+2)
  args : Inputs r k l p
  rsp : R r l 4 = R r k 4
  saved : ∀ j, callee j → R r l j = R r k j
  flow : Flow r k l (SavedBytes (R r k 4) size)

structure Block (r : KernelRun) (k l : Nat) (root pc : Word) : Prop where
  dest : Reached r l root pc
  still : Still r k l
  regs : ∀ j, R r l j = R r k j

theorem blockPair (x : Retained r k root pc) (y : Retained r (k+1) root q) :
    Block r k (k+2) root q :=
  ⟨y.dest, x.still.trans y.still, fun j => (y.regs j).trans (x.regs j)⟩

theorem Inputs.move (h : Inputs r k l p) (eq : ∀ j, j ≠ 0 → R r u j = R r l j) :
    Inputs r k u p :=
  ⟨(eq 7 (by decide)).trans h.proc, (eq 6 (by decide)).trans h.first,
    (eq 2 (by decide)).trans h.second, (eq 1 (by decide)).trans h.third⟩

structure Framed (r : KernelRun) (k l : Nat) (root ret pc : Word) (depth size : Nat) : Prop where
  dest : Reached r l root pc
  stack : Stack r l (depth+1) [R r k 5, ret]
  rsp : R r l 4 = R r k 4 - 8
  saved : ∀ j, callee j → j ≠ 4 → j ≠ 5 → R r l j = R r k j
  flow : Flow r k l (SavedBytes (R r k 4) size)

variable {size : Nat}

theorem Framed.next (h : Framed r k l root ret pc depth size)
    (t : Block r l u root q) : Framed r k u root ret q depth size :=
  ⟨t.dest, h.stack.still t.still (t.regs 4), (t.regs 4).trans h.rsp,
    fun j hj h4 h5 => (t.regs j).trans (h.saved j hj h4 h5), h.flow.trans (.plain t.still)⟩

theorem Framed.stackFlow (h : Framed r k l root ret pc depth size) :
    Flow r k l (StackPart (R r k 4)) := h.flow.allow fun _ hs => hs.1

theorem callHead (o : Ordinary r) (e : Call r k root ret p nr depth) (take : Bool)
    (ok : decide (nr.toNat ≤ 36) = take) :
    Framed r k (k+6) root ret (if take then 0x20829a else 0x208298) depth 8 ∧
    R r (k+6) 8 = nr ∧ R r (k+6) 7 = p ∧ R r (k+6) 0 = 0xffffffffffffffda := by
  have s1 : Pushed r k root 0x208281 (R r k 4 - 8) (R r k 5) :=
    push o e.entry.dest rfl e.entry.stack.free.fst 0x55 (by unfold PushOpcode; decide) b208280
  have s2 : Changed r (k+1) root 0x208284 5 (R r (k+1) 4) :=
    mov64RRStep o s1.dest 0x48 0xe5 (by decide) rfl b208281
  have f2 := (pushBytes s1).trans (.plain s2.still)
  have arg : R r (k+2) 7 = p :=
    (s2.other 7 (by decide)).trans ((s1.regs 7 (by decide)).trans e.arg)
  have s3 := nrStep o s2.dest arg
    ((e.mem.flow f2).field (off := 0x270) e.ptr (by decide))
  have nr3 : R r (k+3) 8 = nr :=
    s3.val.trans ((fieldRead (off := 0x270) (n := 64)
      (f2.allow fun _ x => x.1) e.ptr (by decide)).trans e.number)
  have err : Changed r (k+3) root 0x208292 0 0xffffffffffffffda :=
    mov64Imm32Step o s3.dest 0x48 0xc0 (by decide) rfl rfl 0xffffffda b20828b
  obtain ⟨s4, fl⟩ := cmp64Imm8Step o err.dest 0x49 0xf8 36 (by decide) rfl rfl b208292
  have test : cc (stage r (k+5)) 6 = take := by
    rw [cc, fl, belowOrEqual]
    change decide ((R r (k+4) 8).toNat ≤ 36) = take
    rw [show R r (k+4) 8 = nr from (err.other 8 (by decide)).trans nr3]; exact ok
  have s5 := cond8 o s4.dest 6 2 take test b208296 (by decide)
  have dest : Reached r (k+6) root (if take then 0x20829a else 0x208298) :=
    Trap.rebase s5.dest (by cases take <;> decide)
  have st := (((s2.still.trans s3.still).trans err.still).trans s4.still).trans s5.still
  have same (j : BitVec 5) (h5 : j ≠ 5) (h8 : j ≠ 8) (h0 : j ≠ 0) : R r (k+6) j = R r (k+1) j :=
    (s5.regs j).trans ((s4.regs j).trans ((err.other j h0).trans ((s3.other j h8).trans (s2.other j h5))))
  have rsp := same 4 (by decide) (by decide) (by decide)
  refine ⟨⟨dest, (e.entry.stack.push s1).still st rsp, rsp.trans s1.ptr, ?_,
    (pushBytes s1).trans (.plain st)⟩, (s5.regs 8).trans ((s4.regs 8).trans ((err.other 8 (by decide)).trans nr3)),
    (same 7 (by decide) (by decide) (by decide)).trans ((s1.regs 7 (by decide)).trans e.arg),
    (s5.regs 0).trans ((s4.regs 0).trans err.val)⟩
  intro j hj h4 h5
  exact (same j h5 ((by decide +kernel : ∀ i, callee i → i ≠ 8) j hj) (noRax hj)).trans (s1.regs j h4)

structure Node (r : KernelRun) (k l : Nat) (root ret p nr pc : Word) (depth : Nat) : Prop
    extends Framed r k l root ret pc depth 8 where
  args : Inputs r k l p
  number : R r l 8 = nr

theorem startTree (o : Ordinary r) (e : Call r k root ret p nr depth) (small : nr.toNat ≤ 36) :
    Node r k (k+9) root ret p nr 0x2082af depth := by
  obtain ⟨h, num5, arg, _⟩ := callHead o e true (decide_eq_true small)
  have s6 : Changed r (k+6) root 0x2082a1 6 (D r (k+6) (p+0x248) 64) :=
    load64Step o h.dest 0x48 (by decide) 6 (.base 7 (.d32 0x248)) (by decide) rfl rfl b20829a
      (by change R r (k+6) 7 + 0x248 = p + 0x248; rw [arg])
      ((e.mem.flow h.flow).field (off := 0x248) e.ptr (by decide))
  have f6 := h.stackFlow.trans (.plain s6.still)
  have arg6 : R r (k+7) 7 = p := (s6.other 7 (by decide)).trans arg
  have s7 : Changed r (k+7) root 0x2082a8 2 (D r (k+7) (p+0x250) 64) :=
    load64Step o s6.dest 0x48 (by decide) 2 (.base 7 (.d32 0x250)) (by decide) rfl rfl b2082a1
      (by change R r (k+7) 7 + 0x250 = p + 0x250; rw [arg6])
      ((e.mem.flow f6).field (off := 0x250) e.ptr (by decide))
  have f7 := f6.trans (.plain s7.still)
  have arg7 : R r (k+8) 7 = p := (s7.other 7 (by decide)).trans arg6
  have s8 : Changed r (k+8) root 0x2082af 1 (D r (k+8) (p+0x258) 64) :=
    load64Step o s7.dest 0x48 (by decide) 1 (.base 7 (.d32 0x258)) (by decide) rfl rfl b2082a8
      (by change R r (k+8) 7 + 0x258 = p + 0x258; rw [arg7])
      ((e.mem.flow f7).field (off := 0x258) e.ptr (by decide))
  have st := (s6.still.trans s7.still).trans s8.still
  have keep (j : BitVec 5) (hj : j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 6) : R r (k+9) j = R r (k+6) j :=
    (s8.other j hj.1).trans ((s7.other j hj.2.1).trans (s6.other j hj.2.2))
  have rsp := keep 4 (by decide)
  refine ⟨⟨s8.dest, h.stack.still st rsp, rsp.trans h.rsp, ?_, h.flow.trans (.plain st)⟩,
    ⟨(s8.other 7 (by decide)).trans arg7, ?_, ?_, ?_⟩, (keep 8 (by decide)).trans num5⟩
  · intro j hj h4 h5
    exact (keep j ((by decide +kernel : ∀ i, callee i → i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6) j hj)).trans
      (h.saved j hj h4 h5)
  · exact (s8.other 6 (by decide)).trans ((s7.other 6 (by decide)).trans
      (s6.val.trans (fieldRead (off := 0x248) h.stackFlow e.ptr (by decide))))
  · exact (s8.other 2 (by decide)).trans
      (s7.val.trans (fieldRead (off := 0x250) f6 e.ptr (by decide)))
  · exact s8.val.trans (fieldRead (off := 0x258) f7 e.ptr (by decide))

theorem Node.advance (h : Node r k l root ret p nr pc depth) (t : Block r l u root q) :
    Node r k u root ret p nr q depth :=
  ⟨h.toFramed.next t, h.args.move (fun j _ => t.regs j), (t.regs 8).trans h.number⟩

theorem cmpBranch8 (o : Ordinary r) (h : Node r k l root ret p nr pc depth)
    (imm : BitVec 8) (id : BitVec 4) (disp : BitVec 8) (take : Bool)
    (part : Slice pc (0x49 :: 0x83 :: 0xf8 :: immBytes 8 imm))
    (jump : Slice (pc+4) (jccOpcode8 id :: immBytes 8 disp))
    (test : condHolds id (cmpSpec nr (imm.signExtend 64)) = take)
    (lo : (branchTarget (pc+4) 2 (disp.signExtend 64)).toNat < 2^32)
    (to : (if take then branchTarget (pc+4) 2 (disp.signExtend 64) else (pc+4)+2) = q) :
    Node r k (l+2) root ret p nr q depth := by
  obtain ⟨s, f⟩ := cmp64Imm8Step o h.dest 0x49 0xf8 imm (by decide) rfl rfl part
  have t := cond8 o s.dest id disp take (by
    rw [cc, f]
    change condHolds id (cmpSpec (R r l 8) (imm.signExtend 64)) = take
    rw [h.number]; exact test) jump lo
  rw [to] at t
  exact h.advance (blockPair s t)

theorem cmpBranch32 (o : Ordinary r) (h : Node r k l root ret p nr pc depth)
    (imm : BitVec 8) (id : BitVec 4) (disp : BitVec 32) (take : Bool)
    (part : Slice pc (0x49 :: 0x83 :: 0xf8 :: immBytes 8 imm))
    (jump : Slice (pc+4) (0x0f :: jccOpcode32 id :: immBytes 32 disp))
    (test : condHolds id (cmpSpec nr (imm.signExtend 64)) = take)
    (lo : (branchTarget (pc+4) 6 (disp.signExtend 64)).toNat < 2^32)
    (to : (if take then branchTarget (pc+4) 6 (disp.signExtend 64) else (pc+4)+6) = q) :
    Node r k (l+2) root ret p nr q depth := by
  obtain ⟨s, f⟩ := cmp64Imm8Step o h.dest 0x49 0xf8 imm (by decide) rfl rfl part
  have t := cond32 o s.dest id disp take (by
    rw [cc, f]
    change condHolds id (cmpSpec (R r l 8) (imm.signExtend 64)) = take
    rw [h.number]; exact test) jump lo
  rw [to] at t
  exact h.advance (blockPair s t)

theorem finishTailRegs (o : Ordinary r) (e : Call r k root ret p nr depth)
    (h : Framed r k l root ret pc depth size) (args : Inputs r k l p)
    (disp : BitVec 32) (part : Slice pc [0x5d])
    (jump : Slice (pc+1) (0xe9 :: immBytes 32 disp))
    (lo : (branchTarget (pc+1) 5 (disp.signExtend 64)).toNat < 2^32)
    (to : branchTarget (pc+1) 5 (disp.signExtend 64) = q) :
    Tail r k (l+2) root ret p q depth size ∧
    (∀ i, i ≠ 5 → i ≠ 4 → R r (l+2) i = R r l i) := by
  have s : Popped r l root (pc+1) (R r l 4) 5 (R r k 5) :=
    pop o h.dest rfl h.stack.words.first 0x5d (by unfold PopOpcode; decide) (by decide) part
  have j := jump32 o s.dest disp jump lo
  rw [to] at j
  have f := h.flow.trans (.plain (s.still.trans j.still))
  have rsp : R r (l+2) 4 = R r k 4 := (j.regs 4).trans (s.ptr.trans
    (by rw [h.rsp, BitVec.sub_add_cancel]))
  have keep (i : BitVec 5) (h5 : i ≠ 5) (h4 : i ≠ 4) :=
    (j.regs i).trans (s.regs i h5 h4)
  refine ⟨?_, keep⟩
  have st : Stack r (l+2) (depth+2) [ret] := by
    apply Stack.start
    · rw [show reg (stage r (l+2)) 4 = R r k 4 from rsp]
      exact Channel.flowSpace f e.entry.stack.free
    · rw [show reg (stage r (l+2)) 4 = R r k 4 from rsp]
      apply Channel.flowContains f e.entry.stack.words.first
      intro i hi hs
      have := (e.entry.stack.words.first.toCell.writable.toBacked.addr hi)
      have := hs.1.2
      unfold R at *
      omega
  refine ⟨⟨j.dest, st, e.entry.low⟩, ⟨(keep 7 (by decide) (by decide)).trans args.proc,
    (keep 6 (by decide) (by decide)).trans args.first, (keep 2 (by decide) (by decide)).trans args.second,
    (keep 1 (by decide) (by decide)).trans args.third⟩, rsp, ?_, f⟩
  intro i hi
  by_cases h4 : i = 4
  · subst i; exact rsp
  by_cases h5 : i = 5
  · subst i; exact (j.regs 5).trans s.val
  exact (keep i h5 h4).trans (h.saved i hi h4 h5)

theorem finishTail (o : Ordinary r) (e : Call r k root ret p nr depth)
    (h : Framed r k l root ret pc depth size) (args : Inputs r k l p)
    (disp : BitVec 32) (part : Slice pc [0x5d])
    (jump : Slice (pc+1) (0xe9 :: immBytes 32 disp))
    (lo : (branchTarget (pc+1) 5 (disp.signExtend 64)).toNat < 2^32)
    (to : branchTarget (pc+1) 5 (disp.signExtend 64) = q) :
    Tail r k (l+2) root ret p q depth size :=
  (finishTailRegs o e h args disp part jump lo to).1

theorem setError (o : Ordinary r) (h : Reached r k root pc)
    (imm : BitVec 32) (part : Slice pc (0x48 :: 0xc7 :: 0xc0 :: immBytes 32 imm)) :
    Changed r k root (pc+7) 0 (imm.signExtend 64) :=
  mov64Imm32Step o h 0x48 0xc0 (by decide) rfl rfl imm part

theorem Framed.error (o : Ordinary r) (h : Framed r k l root ret pc depth 8)
    (imm : BitVec 32) (part : Slice pc (0x48 :: 0xc7 :: 0xc0 :: immBytes 32 imm)) :
    Framed r k (l+1) root ret (pc+7) depth 8 ∧ R r (l+1) 0 = imm.signExtend 64 ∧
    (∀ j, j ≠ 0 → R r (l+1) j = R r l j) := by
  have s := setError o h.dest imm part
  exact ⟨⟨s.dest,h.stack.still s.still (s.other 4 (by decide)),(s.other 4 (by decide)).trans h.rsp,
    fun i hi h4 h5 => (s.other i (noRax hi)).trans (h.saved i hi h4 h5),
    h.flow.trans (.plain s.still)⟩,s.val,s.other⟩

theorem errorRet (o : Ordinary r) (h : Framed r k l root ret 0x208298 depth 8)
    (low : ret.toNat < 2^32) (val : R r l 0 = v) :
    SyscallResult r k (l+2) root ret (R r k 4) v (SavedBytes (R r k 4) 8) := by
  have s : Popped r l root 0x208299 (R r l 4) 5 (R r k 5) :=
    pop o h.dest rfl h.stack.words.first 0x5d (by unfold PopOpcode; decide) (by decide) b208298
  have t := leave o s.dest s.ptr (h.stack.words.rest.first.move s.below) low b208299
  refine ⟨t.dest, t.val.trans (by rw [h.rsp, BitVec.sub_add_cancel]),
    (t.other 0 (by decide)).trans ((s.regs 0 (by decide) (by decide)).trans val),
    ?_, h.flow.trans (.plain (s.still.trans t.still))⟩
  intro j hj h4
  refine (t.other j h4).trans ?_
  by_cases h5 : j = 5
  · subst j; exact s.val
  exact (s.regs j h5 h4).trans (h.saved j hj h4 h5)

theorem doSyscall_enosys (o : Ordinary r) (e : Call r k root ret p nr depth)
    (bad : 37 ≤ nr.toNat) :
    SyscallResult r k (k+8) root ret (R r k 4) 0xffffffffffffffda (SavedBytes (R r k 4) 8) := by
  obtain ⟨h, _, _, val⟩ := callHead o e false (decide_eq_false (by omega))
  exact errorRet o h e.entry.low val

/-- Calls authorized by the service slot and its can_net bit. -/
def ServiceNr (nr : Word) : Prop := nr = 34 ∨ nr = 35 ∨ nr = 36

theorem route_service (o : Ordinary r) (e : Call r k root ret p nr depth) (hn : ServiceNr nr) :
    Node r k (k+19) root ret p nr 0x20848e depth := by
  have n8 := startTree o e (by rcases hn with rfl | rfl | rfl <;> decide)
  have n10 := cmpBranch8 (q := 0x2082da) o n8 17 7 0x25 true b2082af b2082b3
    (by rcases hn with rfl | rfl | rfl <;> decide +kernel) (by decide) (by decide)
  have n12 := cmpBranch8 (q := 0x208320) o n10 26 7 0x40 true b2082da b2082de
    (by rcases hn with rfl | rfl | rfl <;> decide +kernel) (by decide) (by decide)
  have n14 := cmpBranch8 (q := 0x20838e) o n12 30 7 0x68 true b208320 b208324
    (by rcases hn with rfl | rfl | rfl <;> decide +kernel) (by decide) (by decide)
  have n16 := cmpBranch32 (q := 0x208432) o n14 32 7 0x9a true b20838e b208392
    (by rcases hn with rfl | rfl | rfl <;> decide +kernel) (by decide) (by decide)
  have n18 := cmpBranch8 (q := 0x20848e) o n16 33 5 0x56 true b208432 b208436
    (by rcases hn with rfl | rfl | rfl <;> decide +kernel) (by decide) (by decide)
  exact n18

theorem route_tx (o : Ordinary r) (e : Call r k root ret p 34 depth) :
    Node r k (k+19) root ret p 34 0x20848e depth :=
  route_service o e (.inl rfl)

theorem route_rx (o : Ordinary r) (e : Call r k root ret p 35 depth) :
    Node r k (k+19) root ret p 35 0x20848e depth :=
  route_service o e (.inr (.inl rfl))

theorem route_read_api_token (o : Ordinary r) (e : Call r k root ret p 36 depth) :
    Node r k (k+19) root ret p 36 0x20848e depth :=
  route_service o e (.inr (.inr rfl))

def NetDenied (m : Ram) (p : Word) : Prop :=
  p ≠ 0x20d210 ∨ memLoad m 0x20d1f0 32 ≠ 0 ∨ memLoad m 0x20d4c0 32 ≠ 1 ∨
  memLoad m 0x20d4d0 32 = 0

def NetAllowed (m : Ram) (p : Word) : Prop :=
  p = 0x20d210 ∧ memLoad m 0x20d1f0 32 = 0 ∧ memLoad m 0x20d4c0 32 = 1 ∧
  memLoad m 0x20d4d0 32 ≠ 0

structure Gate (r : KernelRun) (k l : Nat) (root ret p nr pc : Word) (depth : Nat) : Prop
    extends Framed r k l root ret pc depth 8 where
  args : Inputs r k l p
  number : R r l 8 = nr
  errorVal : R r l 0 = 0xffffffffffffffff

theorem Gate.nextCheck (g : Gate r k l root ret p nr pc depth) (s : Block r l u root q) :
    Gate r k u root ret p nr q depth :=
  ⟨g.toFramed.next s, g.args.move (fun j _ => s.regs j),
   (s.regs 8).trans g.number, (s.regs 0).trans g.errorVal⟩

theorem enterGate (o : Ordinary r) (e : Call r k root ret p nr depth) (hn : ServiceNr nr) :
    Gate r k (k+20) root ret p nr 0x208495 depth := by
  have n := route_service o e hn
  obtain ⟨f, val, eq⟩ := n.toFramed.error o 0xffffffff b20848e
  exact ⟨f, n.args.move eq, (eq 8 (by decide)).trans n.number, val⟩

theorem gatePtr (o : Ordinary r) (g : Gate r k l root ret p nr 0x208495 depth)
    (take : Bool) (test : decide (p ≠ 0x20d210) = take) :
    Gate r k (l+2) root ret p nr (if take then 0x208298 else 0x2084a2) depth := by
  obtain ⟨s, f⟩ := cmp64Imm32Step o g.dest 0x48 0xff 0x20d210 (by decide) rfl rfl b208495
  have h : cc (stage r (l+1)) 5 = take := by
    rw [cc, f, condHolds_5, cmpSpec_ZF]
    change (!(R r l 7 == 0x20d210)) = take
    rw [g.args.proc, ←test]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
  have t := cond32 o s.dest 5 0xfffffdf6 take h b20849c (by decide)
  exact g.nextCheck ⟨Trap.rebase t.dest (by cases take <;> decide),
    s.still.trans t.still, fun j => (t.regs j).trans (s.regs j)⟩

theorem gateSlot (o : Ordinary r) (mem : ProcMem (M r k))
    (g : Gate r k l root ret p nr 0x2084a2 depth)
    (take : Bool) (test : decide (D r k 0x20d1f0 32 ≠ 0) = take) :
    Gate r k (l+2) root ret p nr (if take then 0x208298 else 0x2084af) depth := by
  obtain ⟨s, f⟩ := cmpMem32LowStep o g.dest (.rip 0x4d47) (by decide) rfl rfl 0 b2084a2
    (a := 0x20d1f0) rfl ((mem.flow g.flow).read (by decide) (by decide))
  have h : cc (stage r (l+1)) 5 = take := by
    rw [cc, f, condHolds_5, cmpSpec_ZF]
    change (!(D r l 0x20d1f0 32 == 0)) = take
    rw [stackRead g.stackFlow (by decide), ←test]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
  have t := cond32 o s.dest 5 0xfffffde9 take h b2084a9 (by decide)
  exact g.nextCheck ⟨Trap.rebase t.dest (by cases take <;> decide),
    s.still.trans t.still, fun j => (t.regs j).trans (s.regs j)⟩

theorem gateState (o : Ordinary r) (mem : ProcMem (M r k))
    (g : Gate r k l root ret p nr 0x2084af depth)
    (take : Bool) (test : decide (D r k 0x20d4c0 32 ≠ 1) = take) :
    Gate r k (l+2) root ret p nr (if take then 0x208298 else 0x2084bc) depth := by
  obtain ⟨s, f⟩ := cmpMem32LowStep o g.dest (.rip 0x500a) (by decide) rfl rfl 1 b2084af
    (a := 0x20d4c0) rfl ((mem.flow g.flow).read (by decide) (by decide))
  have h : cc (stage r (l+1)) 5 = take := by
    rw [cc, f, condHolds_5, cmpSpec_ZF]
    change (!(D r l 0x20d4c0 32 == 1)) = take
    rw [stackRead g.stackFlow (by decide), ←test]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
  have t := cond32 o s.dest 5 0xfffffddc take h b2084b6 (by decide)
  exact g.nextCheck ⟨Trap.rebase t.dest (by cases take <;> decide),
    s.still.trans t.still, fun j => (t.regs j).trans (s.regs j)⟩

theorem gateCap (o : Ordinary r) (mem : ProcMem (M r k))
    (g : Gate r k l root ret p nr 0x2084bc depth)
    (take : Bool) (test : decide (D r k 0x20d4d0 32 = 0) = take) :
    Gate r k (l+2) root ret p nr (if take then 0x208298 else 0x2084c9) depth := by
  obtain ⟨s, f⟩ := cmpMem32LowStep o g.dest (.rip 0x500d) (by decide) rfl rfl 0 b2084bc
    (a := 0x20d4d0) rfl ((mem.flow g.flow).read (by decide) (by decide))
  have h : cc (stage r (l+1)) 4 = take := by
    rw [cc, f, condHolds_4, cmpSpec_ZF]
    change (D r l 0x20d4d0 32 == 0) = take
    rw [stackRead g.stackFlow (by decide), ←test]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  have t := cond32 o s.dest 4 0xfffffdcf take h b2084c3 (by decide)
  exact g.nextCheck ⟨Trap.rebase t.dest (by cases take <;> decide),
    s.still.trans t.still, fun j => (t.regs j).trans (s.regs j)⟩

theorem doSyscall_net_deny (o : Ordinary r) (e : Call r k root ret p nr depth)
    (hn : ServiceNr nr) (no : NetDenied (M r k) p) :
    ∃ l, (l = k+24 ∨ l = k+26 ∨ l = k+28 ∨ l = k+30) ∧
      SyscallResult r k l root ret (R r k 4) 0xffffffffffffffff (SavedBytes (R r k 4) 8) := by
  have g := enterGate o e hn
  by_cases hp : p ≠ 0x20d210
  · have t := gatePtr o g true (decide_eq_true hp)
    exact ⟨k+24, .inl rfl, errorRet o t.toFramed e.entry.low t.errorVal⟩
  have a1 := gatePtr o g false (decide_eq_false hp)
  by_cases hs : D r k 0x20d1f0 32 ≠ 0
  · have t := gateSlot o e.mem a1 true (decide_eq_true hs)
    exact ⟨k+26, .inr (.inl rfl), errorRet o t.toFramed e.entry.low t.errorVal⟩
  have a2 := gateSlot o e.mem a1 false (decide_eq_false hs)
  by_cases hr : D r k 0x20d4c0 32 ≠ 1
  · have t := gateState o e.mem a2 true (decide_eq_true hr)
    exact ⟨k+28, .inr (.inr (.inl rfl)), errorRet o t.toFramed e.entry.low t.errorVal⟩
  have a3 := gateState o e.mem a2 false (decide_eq_false hr)
  have bad : D r k 0x20d4d0 32 = 0 := ((no.resolve_left hp).resolve_left hs).resolve_left hr
  have t := gateCap o e.mem a3 true (decide_eq_true bad)
  exact ⟨k+30, .inr (.inr (.inr rfl)), errorRet o t.toFramed e.entry.low t.errorVal⟩

theorem doSyscall_net_allow (o : Ordinary r) (e : Call r k root ret p nr depth)
    (hn : ServiceNr nr) (ok : NetAllowed (M r k) p) :
    Tail r k (k+33) root ret p (if nr = 34 then 0x2094b0 else 0x200a30) depth 8 ∧
    R r (k+33) 7 = 0x20d210 := by
  obtain ⟨hp, hs, hr, hc⟩ := ok
  have g := enterGate o e hn
  have a1 := gatePtr o g false (decide_eq_false (fun h => h hp))
  have a2 := gateSlot o e.mem a1 false (decide_eq_false (fun h => h hs))
  have a3 := gateState o e.mem a2 false (decide_eq_false (fun h => h hr))
  have a4 := gateCap o e.mem a3 false (decide_eq_false hc)
  have s : Changed r (k+28) root 0x2084ce 7 0x20d210 :=
    mov32Imm32Step o a4.dest 0xbf (by unfold MovImmOpcode; decide) 0x20d210 b2084c9
  obtain ⟨t, f⟩ := cmp64Imm8Step o s.dest 0x49 0xf8 34 (by decide) rfl rfl b2084ce
  have h : cc (stage r (k+30)) 5 = decide (nr ≠ 34) := by
    rw [cc, f, condHolds_5, cmpSpec_ZF]
    change (!(R r (k+29) 8 == 34)) = _
    rw [show R r (k+29) 8 = nr from (s.other 8 (by decide)).trans a4.number]
    rcases hn with rfl | rfl | rfl <;> decide
  have j := cond8 o t.dest 5 0x2a _ h b2084d2 (by decide)
  have block : Block r (k+28) (k+31) root (if nr = 34 then 0x2084d4 else 0x2084fe) := by
    refine ⟨Trap.rebase j.dest (by rcases hn with rfl | rfl | rfl <;> decide),
      (s.still.trans t.still).trans j.still, fun i => (j.regs i).trans ((t.regs i).trans ?_)⟩
    by_cases hi : i = 7
    · subst i; exact s.val.trans (hp.symm.trans a4.args.proc.symm)
    exact s.other i hi
  have n := a4.nextCheck block
  have tail : Tail r k (k+33) root ret p (if nr = 34 then 0x2094b0 else 0x200a30) depth 8 := by
    by_cases tx : nr = 34
    · rw [ite_eq_left tx] at n ⊢
      exact finishTail o e n.toFramed n.args 0xfd6 b2084d4 b2084d5 (by decide) (by decide)
    · rw [ite_eq_right tx] at n ⊢
      exact finishTail o e n.toFramed n.args 0xffff852c b2084fe b2084ff (by decide) (by decide)
  exact ⟨tail, tail.args.proc.trans hp⟩

/-- The shared input handler re-reads the saved syscall number. The gate wrote only
the kernel stack, so this is the same number checked by do_syscall. -/
theorem doSyscall_service_input (o : Ordinary r) (e : Call r k root ret p nr depth)
    (hn : nr = 35 ∨ nr = 36) (ok : NetAllowed (M r k) p) :
    Tail r k (k+35) root ret p (if nr = 35 then 0x2096d0 else 0x200a3e) depth 8 := by
  obtain ⟨t, _⟩ := doSyscall_net_allow o e (.inr hn) ok
  have notTx : nr ≠ 34 := by rcases hn with rfl | rfl <;> decide
  rw [ite_eq_right notTx] at t
  obtain ⟨s, f⟩ := Trap.cmpMem64Imm8Step o t.entry.dest 0x48 (by decide) (.base 7 (.d32 0x270))
    (by decide) rfl rfl 35 b200a30 (src := p + 0x270)
    (by change R r (k+33) 7 + 0x270 = p + 0x270; rw [t.args.proc])
    ((e.mem.flow t.flow).field (off := 0x270) e.ptr (by decide))
  have same : D r (k+33) (p+0x270) 64 = nr :=
    (fieldRead (off := 0x270) (n := 64) (t.flow.allow fun _ x => x.1) e.ptr (by decide)).trans e.number
  have test : cc (stage r (k+34)) 4 = decide (nr = 35) := by
    have inv (z : Cpu) : cc z 4 = !(cc z 5) := by
      rw [cc,cc,condHolds_4,condHolds_5,Bool.not_not]
    rw [inv, f, Bool.not_not]
    change (D r (k+33) (p+0x270) 64 == 35) = _
    rw [same]
    rcases hn with rfl | rfl <;> decide
  have j := cond32 o s.dest 4 0x8c92 _ test b200a38 (by decide)
  have b := blockPair s j
  exact ⟨⟨Trap.rebase b.dest (by rcases hn with rfl | rfl <;> decide),
      t.entry.stack.still b.still (b.regs 4), t.entry.low⟩,
    t.args.move (fun i _ => b.regs i), (b.regs 4).trans t.rsp,
    fun i hi => (b.regs i).trans (t.saved i hi), t.flow.trans (.plain b.still)⟩

end Dispatch
end JobChannel.HTTPS.Agent.Low
