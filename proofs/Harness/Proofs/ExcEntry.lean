import Harness.Proofs.ExcEntryOps
import Harness.Proofs.ProcSignal
import Harness.Proofs.TrapExit
import Harness.Proofs.ScheduleLoad
import Harness.Proofs.RoleAuthority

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

private theorem lifeGlobal (f : LifeFlow r k l sp slot) (gc : GlobalConfinement (M r k)) :
    GlobalConfinement (M r l) := by
  have same : SameAuthority (M r k) (M r l) := by
    intro s
    change D r l (proc s + num 704) 32 = D r k (proc s + num 704) 32 ∧
      D r l (proc s + num 708) 32 = D r k (proc s + num 708) 32 ∧
      D r l (proc s + num 712) 32 = D r k (proc s + num 712) 32
    rw [procPlus,procPlus,procPlus]
    exact ⟨f.authority s 704 (.inl rfl),f.authority s 708 (.inr (.inl rfl)),
      f.authority s 712 (.inr (.inr rfl))⟩
  exact ⟨f.confined gc.1,same.preserve gc.2⟩

structure Terminated (r : KernelRun) (k : Nat) (s : Slot) : Prop where
  cwd : D r k (field s 724) 32 = 0
  count : D r k (MappedCount s) 64 = 0
  leaves : ClearedLeaves (M r k) s 32768
  files : ∀ j, fdOfile (M r k) s j = 0 ∧ fdFlags (M r k) s j = 0
  state : Freed (M r k) s ∨ D r k (field s 688) 32 = 3

private theorem terminated (z : ExitCall r k l root ret sp slot) : Terminated r l slot := by
  obtain ⟨a,b,c,_,_,d⟩ := procExit_final z.result
  exact ⟨a,b,c,z.result.closed.1,d⟩

structure BadResume (r : KernelRun) (k l : Nat) (root sp tf : Word) (s : Slot) : Prop where
  dest : Reached r l (Sched.rootOf none) 0x201f30
  rsp : R r l 4 = sp
  di : R r l 7 = tf
  active : D r k 0x20d1f0 32 ≠ 0xffffffff
  current : D r l 0x20d1f0 32 = Sched.key none
  status : D r l (field s 720) 32 = 11
  frame : LifeFlow r k l sp s
  trace : ∃ j, ExitCall r (k+12) j root 0x200dc1 (sp-8-8-8) s ∧
    R r (k+12) 6 = 11 ∧ Terminated r j s ∧ l = j + 5
  quiet : ∀ i, k ≤ i → i < l → NoIssue r i
  confined : GlobalConfinement (M r l)

theorem trap_bad_resume (o : Ordinary r) (hw : Sched.Hardware r)
    (h : Reached r k root 0x200d90) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret)
    (room : Space (M r k) sp 19) (di : R r k 7 = tf)
    (cur : D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val) (e : ExitReady r k root slot)
    (gc : GlobalConfinement (M r k)) :
    ∃ l, BadResume r k l root sp tf slot := by
  unfold R at ptr
  have stk0 : Stack r k 19 [ret] := Stack.start (by rw [ptr]; exact room) (by rw [ptr]; exact top)
  have le0 : (reg (stage r k) 4).toNat ≤ sp.toNat := Nat.le_of_eq (congrArg BitVec.toNat ptr)
  have p0 := push o h rfl stk0.free.fst 0x55 (by unfold PushOpcode; decide) b200d90
  have stk1 := stk0.push p0
  have le1 : (reg (stage r (k+1)) 4).toNat ≤ sp.toNat := by rw [p0.ptr]; exact sub8_le stk0.free.fst le0
  have p1 := mov64RRStep o p0.dest 0x48 0xe5 (by decide) rfl b200d91
  have stk2 := stk1.still p1.still (p1.other 4 (by decide))
  have le2 : (reg (stage r (k+2)) 4).toNat ≤ sp.toNat := by rw [p1.other 4 (by decide)]; exact le1
  have p2 := push o p1.dest rfl stk2.free.fst 0x53 (by unfold PushOpcode; decide) b200d94
  have stk3 := stk2.push p2
  have le3 : (reg (stage r (k+3)) 4).toNat ≤ sp.toNat := by rw [p2.ptr]; exact sub8_le stk2.free.fst le2
  have p3 := push o p2.dest rfl stk3.free.fst 0x50 (by unfold PushOpcode; decide) b200d95
  have stk4 := stk3.push p3
  have fl : Flow r k (k+4) (StackPart sp) :=
    ((pushFlow p0 le0).trans (.plain p1.still)).trans ((pushFlow p2 le2).trans (pushFlow p3 le3))
  have pos : reg (stage r (k+4)) 4 = sp-8-8-8 := by rw [p3.ptr, p2.ptr, p1.other 4 (by decide), p0.ptr,ptr]
  have sv3 : reg (stage r (k+2)) 3 = reg (stage r k) 3 := by rw [p1.other 3 (by decide), p0.regs 3 (by decide)]
  have sv0 : reg (stage r (k+3)) 0 = reg (stage r k) 0 := by
    rw [p2.regs 0 (by decide), p1.other 0 (by decide), p0.regs 0 (by decide)]
  have saved := stk4.words
  rw [pos] at saved
  change Words (M r (k+4)) (sp-8-8-8) [reg (stage r (k+3)) 0,reg (stage r (k+2)) 3,reg (stage r k) 5,ret] at saved
  rw [sv0,sv3] at saved
  have arg7 : reg (stage r (k+4)) 7 = reg (stage r k) 7 := by
    rw [p3.regs 7 (by decide), p2.regs 7 (by decide), p1.other 7 (by decide), p0.regs 7 (by decide)]
  obtain ⟨d,st,arg,bx,si,g⟩ := badPrepare o p3.dest (e.live.flow fl) (arg7.trans di)
    ((stackRead fl _ _ (by decide)).trans cur)
  have f := fl.trans (.plain st)
  have cell := room.rest.rest.fst
  obtain ⟨j,z⟩ := callExit o hw d (g.trans pos) cell.hi (flowSpace f room.rest.rest.rest)
    arg (e.stack f top.hi) 0x1af b200dbc (by decide) (by decide)
  have save := z.frame.words (saved.above (.plain st.frame)) cell.lo
  have dest := z.dest
  have cur12 := (stackRead f 0x20d1f0 32 (by decide)).trans cur
  unfold D at cur12
  unfold exitRoot at dest
  rw [ite_eq_left cur12] at dest
  have a0 := mov64RRStep o dest 0x48 0xdf (by decide) rfl b200dc1
  have a1 := add64Imm8Step o a0.dest 0x48 0xc4 8 (by decide) rfl rfl b200dc4
  have pos1 : R r (j+2) 4 = sp-8-8 := by
    have v : R r (j+2) 4 = R r (j+1) 4 + 8 := a1.val
    have ptr' : R r (j+1) 4 = sp-8-8-8 := (a0.other 4 (by decide)).trans
      ((z.keep 4 (by unfold callee; decide)).trans (g.trans pos))
    rw [v,ptr',BitVec.sub_add_cancel]
  have w1 := save.rest.above (mem' := M r (j+2)) (.plain (a0.still.trans a1.still).frame)
  rw [BitVec.sub_add_cancel] at w1
  have a2 := pop o a1.dest pos1 w1.first 0x5b (by unfold PopOpcode; decide) (by decide) b200dc8
  have a3 := pop o a2.dest a2.ptr (w1.rest.first.move a2.below) 0x5d
    (by unfold PopOpcode; decide) (by decide) b200dc9
  have a4 := jump32 o a3.dest 0x1161 b200dca (by decide)
  have tail := ((((a0.still.trans a1.still).trans a2.still).trans a3.still).trans a4.still)
  have le := sub8_le cell (sub8_le room.rest.fst (sub8_le room.fst (Nat.le_refl _)))
  have frame := ((LifeFlow.stack f).trans (z.frame.grow le)).trans (.plain tail)
  have := fieldNat slot (j := 720) (by decide)
  refine ⟨_,a4.dest,(a4.regs 4).trans (a3.ptr.trans (by rw [BitVec.sub_add_cancel,BitVec.sub_add_cancel])),
    ?_,?_,?_,(stillMemLoadEq tail _ _ (by omega)).trans
      (z.status.trans (congrArg (BitVec.setWidth 32) si)),frame,
    ⟨j,z,si,terminated z,rfl⟩,frame.flow.quiet,lifeGlobal frame gc⟩
  · exact (a4.regs 7).trans ((a3.regs 7 (by decide) (by decide)).trans
      ((a2.regs 7 (by decide) (by decide)).trans ((a1.other 7 (by decide)).trans
        (a0.val.trans ((z.keep 3 (by unfold callee; decide)).trans bx)))))
  · rw [cur]
    exact (by decide : ∀ s : Slot, BitVec.ofNat 32 s.val ≠ 0xffffffff) slot
  ·
    have dropped := (procExit_final z.result).2.2.2.2.1
    refine (stillMemLoadEq tail _ _ (by decide)).trans (dropped.trans ?_)
    have c := call o d (a := sp-8-8-8-8) (congrArg (fun x : Word => x - 8) (g.trans pos))
      (flowSpace f room.rest.rest.rest).fst 0x1af b200dbc (by decide)
    have ce := stackRead (Flow.push (z := sp-8-8-8) c (sub8Bound c.entry)) 0x20d1f0 32 (by decide)
    unfold dropOwner
    rw [ite_eq_left (ce.trans cur12)]
    rfl

structure DebugEntry (r : KernelRun) (k : Nat) (root : Word) : Prop where
  dest : Reached r (k+19) root 0x207470
  rsp : R r (k+19) 4 = 0x123ffc8
  regs : ∀ j, j ≠ 4 → R r (k+19) j = R r k j
  clearedDF : dfBit (stage r (k+1)).RFLAGS = 0
  dr6 : (stage r (k+19)).DR6 = (stage r k).DR6
  vec : D r (k+19) 0x123ffc8 64 = 1
  err : D r (k+19) 0x123ffd0 64 = 0
  copied : ∀ i < 5, D r (k+19) (dst i) 64 = D r k (ist i) 64
  user : UserCS (D r (k+19) 0x123ffe0 64)
  stack : StackBacked (M r (k+19))
  flow : Flow r k (k+19) (StackPart kstackTop)
  quiet : ∀ i, k ≤ i → i < k+19 → NoIssue r i
  confined : GlobalConfinement (M r (k+19))

theorem isr_db_ist1 (o : Ordinary r) (h : Reached r k root 0x2071f0)
    (ptr : R r k 4 = 0x121ffd8) (stk : StackBacked (M r k)) (user : UserCS (D r k 0x121ffe0 64))
    (gc : GlobalConfinement (M r k)) : DebugEntry r k root := by
  obtain ⟨s0,df⟩ := startCopy o h ptr stk user
  have s1 := s0.step o (by decide) 8  0x123ffd8 (by decide) (by decide) b207224 b207229
  have s2 := s1.step o (by decide) 16 0x123ffe0 (by decide) (by decide) b207231 b207236
  have s3 := s2.step o (by decide) 24 0x123ffe8 (by decide) (by decide) b20723e b207243
  have s4 := s3.step o (by decide) 32 0x123fff0 (by decide) (by decide) b20724b b207250
  have s5 := s4.step o (by decide) 40 0x123fff8 (by decide) (by decide) b207258 b20725d
  have a := pop o s5.dest s5.ptr s5.saved 0x58 (by unfold PopOpcode; decide) (by decide) b207265
  have b := Trap.mov64Imm32Step o a.dest 0x48 0xc4 (by decide) rfl rfl 0x123ffd8 b207266
  have pos : R r (k+16) 4 = 0x123ffd8 := b.val
  have f : Flow r (k+14) (k+16) (StackPart 0x123ffd8) := .plain (a.still.trans b.still)
  have e := Trap.pushImm8Step (a := 0x123ffd0) o b.dest
    (by change R r (k+16) 4 - 8 = _; rw [pos]; decide)
    ((s5.stack.flow f).cell (by decide) (by decide)) 0 b20726d
  have g := f.trans (Flow.push e (by decide))
  have v := Trap.pushImm8Step (a := 0x123ffc8) o e.dest
    (by rw [e.ptr]; decide) ((s5.stack.flow g).cell (by decide) (by decide)) 1 b20726f
  have j := jump32 o v.dest 0x1fa b207271 (by decide)
  have tail := (Flow.push (z := 0x123ffd0) v (by decide)).trans (.plain j.still)
  have copyEnd : Flow r (k+14) (k+19) (StackPart 0x123ffd8) :=
    g.trans (tail.allow fun _ x => ⟨x.1,Nat.lt_of_lt_of_le x.2 (by decide)⟩)
  have all := s5.flow.trans (copyEnd.allow fun _ x => ⟨x.1,Nat.lt_of_lt_of_le x.2 (by decide)⟩)
  have cp (i : Nat) (hi : i < 5) : D r (k+19) (dst i) 64 = D r k (ist i) 64 := by
    have adr : (dst i).toNat = 0x123ffd8 + 8*i := by
      unfold dst num; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    refine (flowMemLoadEq copyEnd _ _ (by omega) ?_).trans (s5.copied i hi)
    intro t ht hit
    have lo := hit.2
    change _ < 0x123ffd8 at lo
    rw [small_add (by omega)] at lo
    omega
  have cs : D r (k+19) 0x123ffe0 64 = D r k 0x121ffe0 64 := cp 1 (by decide)
  refine ⟨j.dest,(j.regs 4).trans v.ptr,?_,df,congrArg (·.DR6) all.fixed,
    (stillMemLoadEq j.still _ _ (by decide)).trans v.top,?_,cp,by rw [cs]; exact user,
    stk.flow all,all,all.quiet,globalConfinement_stack all gc⟩
  · intro i ne
    refine (j.regs i).trans ((v.regs i ne).trans ((e.regs i ne).trans ((b.other i ne).trans ?_)))
    by_cases z : i = 0
    · subst i; exact a.val
    exact (a.regs i z ne).trans (s5.regs i ne z)
  · refine (flowMemLoadEq tail _ _ (by decide) ?_).trans e.top
    intro i hi hit
    have bad := hit.2
    rw [small_add (by change 0x123ffd0 + i < _; omega)] at bad
    change 0x123ffd0 + i < 0x123ffd0 at bad
    omega

structure FaultCall (r : KernelRun) (k : Nat) (root : Word) : Prop where
  dest : Reached r (k+20) root 0x200d00
  ptr : R r (k+20) 4 = 0x123ff48
  top : Contains (M r (k+20)) 0x123ff48 0x20749b
  di : R r (k+20) 7 = kstackTf
  image : Words (M r (k+20)) kstackTf (faultImage r k)
  vec : D r (k+20) (kstackTf+120) 64 = D r k 0x123ffc8 64
  clearedDF : dfBit (stage r (k+1)).RFLAGS = 0
  stack : StackBacked (M r (k+20))
  flow : Flow r k (k+20) (StackPart kstackTop)
  confined : GlobalConfinement (M r (k+20))

theorem faultCall (o : Ordinary r) (h : Reached r k root 0x207470)
    (ptr : R r k 4 = 0x123ffc8) (stk : StackBacked (M r k)) (user : UserCS (D r k 0x123ffe0 64))
    (gc : GlobalConfinement (M r k)) : FaultCall r k root := by
  obtain ⟨s,df⟩ := saveGprs o h ptr stk user
  have mv := mov64RRStep o s.dest 0x48 0xe7 (by decide) rfl b207493
  have pos : R r (k+19) 4 = kstackTf := (mv.other 4 (by decide)).trans s.ptr
  have c := call (a := 0x123ff48) o mv.dest
    (by change R r (k+19) 4 - 8 = _; rw [pos]; decide)
    ((s.stack.cell (a := 0x123ff48) (by decide) (by decide)).transport mv.below)
    0xffff9865 b207496 (by decide)
  have f := (Flow.plain mv.still).trans (Flow.push (z := kstackTf) c (by decide))
  have all := s.flow.trans (f.allow fun _ x => ⟨x.1,Nat.lt_of_lt_of_le x.2 (by decide)⟩)
  have image := s.image.above (mem' := M r (k+20))
    (fun x lo hi => f.frame x (.inl hi) (fun w => Nat.not_lt_of_ge lo w.2))
  exact ⟨c.dest,c.ptr,⟨c.keep c.entry,c.top⟩,(c.regs 7 (by decide)).trans (mv.val.trans s.ptr),
    image,(Trap.wordsGet image (by change kstackTf.toNat + 8 * 22 ≤ 0x1600000; decide)
      (j := 15) (by change 15 < 22; decide)).value,df,stk.flow all,all,
    globalConfinement_stack all gc⟩

private theorem exitBank (e : ExitReady r k root slot) (f : LifeFlow r k l sp slot)
    (hi : sp.toNat + 8 ≤ 0x1600000) : Sched.Bank r l := by
  refine ⟨?_,fun a ok => ((e.bank.spine a ok).of_agree (ram' := M r l) ?_).mono
    (fun _ h => h.1) (Nat.le_refl _)⟩
  · intro x hx
    have live := e.bank.ram x hx
    unfold Sched.schedulerByte at hx
    exact f.flow.live x (.inl (by omega)) live
  intro x hx
  apply f.flow.frame x (.inr (.inl hx.1))
  have lo := Nat.le_trans (show 0x1a00000 ≤ c6iMetalLayout.pageTables.base.toNat by decide) hx.1.1
  rintro (fd|cwd|un|own|⟨s,head⟩|status)
  · have b := cleanupBounds (slot := slot) (sp := sp) (.inl fd)
    unfold StackPart at b; omega
  · have b := cleanupBounds (slot := slot) (sp := sp) (.inr cwd)
    unfold StackPart at b; omega
  · exact unmapOffSpine hi x un hx
  · rcases own with v|v|v
    · change _ ∧ x.toNat < 0x20d1fc at v; omega
    · have := v.2; omega
    · change _ ∧ x.toNat < 0x20d1f4 at v; omega
  · have := fieldNat s (j := 688) (by decide)
    unfold Header RangeMask at head; omega
  · have := fieldNat slot (j := 720) (by decide)
    unfold RangeMask at status; omega

structure Handoff (r : KernelRun) (k l : Nat) (root : Word) (s : Slot) : Prop where
  entry : FaultCall r k root
  dispatch : FaultDispatched r (k+20) l root 0x123ff48 kstackTf s
  here : Sched.Here r l (Sched.rootOf none) 0x201f30
  saved : Words (M r l) 0x123ff48 (0x20749b :: faultImage r k)
  status : D r l (field s 720) 32 = (faultSignal (D r k 0x123ffc8 64)).setWidth 32
  exit : ∃ i j, k+24 ≤ i ∧ ExitCall r i j root 0x200d7d (0x123ff48-8-8-8) s ∧
    Terminated r j s ∧ l = j+5
  quiet : ∀ i, k ≤ i → i < l → NoIssue r i
  confined : GlobalConfinement (M r l)

theorem faultToScheduler (o : Ordinary r) (hw : Sched.Hardware r)
    (h : Reached r k root 0x207470) (ptr : R r k 4 = 0x123ffc8) (user : UserCS (D r k 0x123ffe0 64))
    (cur : D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val) (e : ExitReady r k root slot)
    (gc : GlobalConfinement (M r k)) :
    ∃ l, Handoff r k l root slot := by
  have stk : StackBacked (M r k) :=
    fun x lo hi => e.bank.ram x (.inr ⟨lo,by omega⟩)
  have c := faultCall o h ptr stk user gc
  have ec := e.stack c.flow (by decide)
  have current := (stackRead c.flow 0x20d1f0 32 (by decide)).trans cur
  obtain ⟨l,z⟩ := fault_dispatch o hw c.dest c.ptr c.top (c.stack.space _ (by decide) (by decide))
    c.di (c.stack.cell (by decide) (by decide)) (by decide) current ec
  have d := z.dest
  unfold exitRoot at d
  unfold D at current
  rw [ite_eq_left current] at d
  have status := z.status
  rw [c.vec] at status
  have saved : Words (M r (k+20)) 0x123ff48 (0x20749b :: faultImage r k) := ⟨c.top,c.image⟩
  obtain ⟨i,j,lo,call,eq⟩ := z.trace
  exact ⟨l,c,z,⟨d,exitBank ec z.frame (by decide)⟩,z.frame.words saved (by decide),status,
    ⟨i,j,lo,call,terminated call,eq⟩,((ProcFlow.ofFlow c.flow).join z.frame.flow).quiet,
    lifeGlobal z.frame c.confined⟩

open Sched (area row key rootOf)
variable {old : Option Slot} {nxt : Slot} {ans : Option Word}

private theorem scheduleOff {y : Nat} (s : Slot)
    (lo : 0x20d210 + 912*s.val + 704 ≤ y)
    (hi : y < 0x20d210 + 912*s.val + 904)
    (miss : y < 0x20d210 + 912*s.val + 716 ∨ 0x20d210 + 912*s.val + 720 ≤ y) :
    ¬ Sched.scheduleWrites 0x123ff48 kstackTf none old nxt ans y := by
  rintro ((pk|sw)|rl)
  · rcases pk with ⟨st,_⟩|⟨_,(v|v)|tr⟩
    · omega
    · unfold area at v; rw [Sched.fieldNat _ (by decide)] at v
      by_cases h : s.val < nxt.val <;> omega
    · unfold area at v; rw [Sched.fieldNat _ (by decide)] at v
      by_cases h : s.val < nxt.val <;> omega
    · have := Sched.transferHigh tr; omega
  · rcases sw with (v|⟨_,a|⟨t,_,f⟩⟩)|(v|⟨_,a⟩)
    · have : 0x123ff18 ≤ y := v.1; omega
    · have : y < 0x20d1fc := a.2; omega
    · unfold area at f; rw [Sched.procNat] at f
      by_cases h : s.val < t.val <;> omega
    · have : 0x123ff18 ≤ y := v.1; omega
    · have : y < 0x20d1f4 := a.2; omega
  · rcases rl with v|v
    · have : 0x123ff50 ≤ y := v.1; omega
    · unfold area at v; rw [Sched.fieldNat _ (by decide)] at v
      by_cases h : s.val = nxt.val <;> omega

private def KeepsPolicy (r : KernelRun) (k l : Nat) : Prop :=
  ∀ (s : Slot) (x : Word), 0x20d210 + 912*s.val + 704 ≤ x.toNat →
    x.toNat < 0x20d210 + 912*s.val + 904 →
    (x.toNat < 0x20d210 + 912*s.val + 716 ∨ 0x20d210 + 912*s.val + 720 ≤ x.toNat) →
    (M r l)[x]? = (M r k)[x]?

private theorem KeepsPolicy.global (f : KeepsPolicy r k l) (gc : GlobalConfinement (M r k)) :
    GlobalConfinement (M r l) := by
  have fd : SameFds (M r k) (M r l) := by
    intro s j
    have a := fdAddr_val s j
    have b := fdFlagsAddr_val s j
    constructor
    · unfold fdOfile
      apply congrArg BitVec.toNat
      apply Sched.loadEq
      intro i hi
      have := small_add (a := fdAddr s j) (i := i) (by omega)
      exact f s _ (by omega) (by omega) (by omega)
    · unfold fdFlags
      apply Sched.loadEq
      intro i hi
      have := small_add (a := fdFlagsAddr s j) (i := i) (by omega)
      exact f s _ (by omega) (by omega) (by omega)
  have au : SameAuthority (M r k) (M r l) := by
    intro s
    have read (off : Nat) (lo : 704 ≤ off) (hi : off ≤ 712) :
        D r l (proc s + num off) 32 = D r k (proc s + num off) 32 := by
      rw [procPlus]
      have a := fieldNat s (j := off) (by omega)
      apply Sched.loadEq
      intro i lt
      have := small_add (a := field s off) (i := i) (by omega)
      exact f s _ (by omega) (by omega) (by omega)
    exact ⟨read 704 (by decide) (by decide),read 708 (by decide) (by decide),read 712 (by decide) (by decide)⟩
  exact ⟨fd.preserve gc.1,au.preserve gc.2⟩

structure Selection (r : KernelRun) (k : Nat) (out next : Slot) (old : Option Slot)
    (stop : Nat) (ans : Option Word) : Prop where
  different : next ≠ out
  roots : Sched.Roots r k none
  owner : D r k 0x20d1f8 32 = key old
  cr : D r k (field next 728) 64 = rootOf (some next)
  plan : Sched.Plan r k none stop next ans
  cs : D r k (row next 18) 64 = 0x2b
  ss : D r k (row next 21) 64 = 0x23
  rip : (D r k (row next 17) 64).toNat < 2^47
  rsp : D r k (field next 716) 32 ≠ 0 → (D r k (row next 20) 64).toNat < 2^47

def frameWord (r : KernelRun) (k i : Nat) := D r k (kstackTf + num (8*i)) 64

def iretFrame (r : KernelRun) (k : Nat) : Trap.HardwareFrame :=
  ⟨frameWord r k 17,0x2b#16,Trap.maskRflags (frameWord r k 19),frameWord r k 20,0x23#16⟩

structure ReturnHardware (r : KernelRun) (next : Slot) : Prop where
  sys : ∀ {i}, Reached r i (rootOf (some next)) 0x2070b7 → R r i 4 = kstackTf →
    R r i 0 = 0 → Trap.SysretHW (stage r i)
  iret : ∀ {i}, Reached r i (rootOf (some next)) 0x2070b7 → R r i 4 = kstackTf →
    R r i 0 ≠ 0 → frameWord r i 18 = 0x2b → frameWord r i 21 = 0x23 →
    (frameWord r i 17).toNat < 2^47 → (frameWord r i 20).toNat < 2^47 →
    @Trap.IretHW (binding r (i+34)) (stage r (i+34)) (iretFrame r i)

structure Returned (r : KernelRun) (k l : Nat) (next : Slot) : Prop where
  user : Trap.UserLanded r k l (rootOf (some next)) Trap.IretMask
  mode : (R r k 0 = 0 ∧ l = k+31) ∨ (R r k 0 ≠ 0 ∧ l = k+35)
  rip : (stage r l).RIP = frameWord r k 17
  rsp : R r l 4 = frameWord r k 20
  rax : R r l 0 = frameWord r k 14

theorem returnUser (o : Ordinary r) (hw : ReturnHardware r nxt)
    (h : Reached r k (rootOf (some nxt)) 0x2070b7) (ptr : R r k 4 = kstackTf)
    (stk : StackBacked (M r k)) (cs : frameWord r k 18 = 0x2b) (ss : frameWord r k 21 = 0x23)
    (ip : (frameWord r k 17).toNat < 2^47)
    (spOk : R r k 0 ≠ 0 → (frameWord r k 20).toNat < 2^47) :
    ∃ l, Returned r k l nxt := by
  by_cases mode : R r k 0 = 0
  · obtain ⟨u,rip,rsp,rax,_⟩ := Trap.trapExitSysretq o h ptr mode stk (hw.sys h ptr mode) cs ss ip
    exact ⟨_,⟨u.order,u.quiet,fun i lo hi x lx _ => u.tick i lo hi x lx id,
      fun x hx _ => u.frame x hx id,u.live,u.cpl3,u.cr3,u.rip,u.flatCS,u.covered⟩,
      .inl ⟨mode,rfl⟩,rip,rsp,rax⟩
  obtain ⟨u,rip,rsp,rax,_⟩ := Trap.trapExitIretq o h ptr mode stk cs ss ip (spOk mode)
    (hw.iret h ptr mode cs ss ip (spOk mode))
  exact ⟨_,u,.inr ⟨mode,rfl⟩,rip,rsp,rax⟩

structure ToTrapExit (r : KernelRun) (k l : Nat) (next : Slot) (old : Option Slot)
    (ans : Option Word) (ret : Word) : Prop where
  load : Sched.Loaded r k l 0x123ff48 kstackTf ret none old next ans
  jump : Retained r l (rootOf (some next)) 0x2070b7
  ptr : R r (l+1) 4 = kstackTf
  mode : R r (l+1) 0 = (D r k (field next 716) 32).setWidth 64
  stack : StackBacked (M r (l+1))
  image : ∀ i < 22, frameWord r (l+1) i =
    if i = 14 then ans.getD (D r k (row next i) 64) else D r k (row next i) 64
  quiet : ∀ i, k ≤ i → i < l+1 → NoIssue r i
  confined : GlobalConfinement (M r (l+1))

variable {stop : Nat}

private theorem scheduleFrom (o : Ordinary r) (hw : Sched.Hardware r)
    (h : Sched.Here r l (rootOf none) 0x201f30) (ptr : R r l 4 = 0x123ff48)
    (top : Contains (M r l) 0x123ff48 ret) (di : R r l 7 = kstackTf)
    (gc : GlobalConfinement (M r l)) (sel : Selection r l slot nxt old stop ans)
    (low : ret.toNat < 2^32) (rel : BitVec 32) (part : Slice ret (0xe9 :: immBytes 32 rel))
    (target : branchTarget ret 5 (rel.signExtend 64) = 0x2070b7) :
    ∃ j, ToTrapExit r l j nxt old ans ret := by
  obtain ⟨j,load⟩ := scheduleAndLoad o hw h ptr ⟨by decide,by decide⟩ top low di
    ⟨by decide,by decide⟩ sel.roots sel.owner sel.cr sel.plan
  have jump := jump32 o load.atEnd.dest rel part (by rw [target]; decide)
  rw [target] at jump
  have stk : StackBacked (M r j) := fun x lo hi => load.atEnd.bank.live x (.inr ⟨lo,by omega⟩)
  have keep : KeepsPolicy r l (j+1) := by
    intro s x lo hi miss
    exact (jump.below x (by omega)).trans
      (load.trail.frame x (.inl (by omega)) (scheduleOff s lo hi miss))
  refine ⟨j,load,jump,(jump.regs 4).trans load.ptr,(jump.regs 0).trans load.mode,
    stk.flow (Flow.plain (P := StackPart kstackTop) jump.still),?_,?_,keep.global gc⟩
  · intro i hi
    have addr : (kstackTf + num (8*i)).toNat = 0x123ff50 + 8*i := by
      have base : kstackTf.toNat = 0x123ff50 := rfl
      unfold num; rw [small_add (by omega),base]
    exact (stillMemLoadEq jump.still (kstackTf + num (8*i)) 64 (by omega)).trans (load.entryImage i hi)
  · intro i lo hi
    by_cases lt : i < j
    · exact load.trail.quiet i lo lt
    have e : i = j := by omega
    subst i; exact jump.quiet

theorem scheduleToExit (o : Ordinary r) (hw : Sched.Hardware r)
    (z : Handoff r k l root slot) (sel : Selection r l slot nxt old stop ans) :
    ∃ j, ToTrapExit r l j nxt old ans 0x20749b :=
  scheduleFrom o hw z.here z.dispatch.rsp z.saved.first z.dispatch.di z.confined sel
    (by decide) 0xfffffc17 b20749b (by decide)

structure Resumed (r : KernelRun) (k l : Nat) (next : Slot) (ans : Option Word) : Prop where
  order : k ≤ l
  quiet : ∀ i, k ≤ i → i < l → NoIssue r i
  confined : GlobalConfinement (M r l)
  cpl : (stage r l).CPL = 3
  cr3 : (stage r l).CR3 = rootOf (some next)
  current : D r l 0x20d1f0 32 = key (some next)
  runnable : D r l (field next 688) 32 = 1
  rip : (stage r l).RIP = D r k (row next 17) 64
  rsp : R r l 4 = D r k (row next 20) 64
  rax : R r l 0 = ans.getD (D r k (row next 14) 64)
  status : ∀ s, D r l (field s 720) 32 = D r k (field s 720) 32

private theorem resume {j : Nat} (e : ToTrapExit r k j nxt old ans ret)
    (v : Returned r (j+1) l nxt) : Resumed r k l nxt ans := by
  have low (x : Word) (lo : x.toNat < 0x1200000) : (M r l)[x]? = (M r j)[x]? :=
    (v.user.frame x (.inl (by omega)) (fun w => Trap.IretMask.offLow w lo)).trans
      (e.jump.below _ (by omega))
  have read (a : Word) (hi : a.toNat + 4 ≤ 0x1200000) : D r l a 32 = D r j a 32 := by
    apply Sched.loadEq
    intro i lt
    exact low _ (by rw [small_add (by omega)]; omega)
  have keep : KeepsPolicy r (j+1) l := by
    intro s x _ hi _
    exact v.user.frame x (.inl (by omega)) (fun w => Trap.IretMask.offLow w (by omega))
  have kj := e.load.trail.order
  have jl := v.user.order
  refine ⟨by omega,?_,keep.global e.confined,v.user.cpl3,v.user.cr3,
    (read _ (by decide)).trans e.load.current,
    (read _ (by rw [Sched.fieldNat _ (by decide)]; omega)).trans e.load.runnable,
    v.rip.trans (e.image 17 (by decide)),v.rsp.trans (e.image 20 (by decide)),
    v.rax.trans (e.image 14 (by decide)),?_⟩
  · intro i lo hi
    by_cases lt : i < j+1
    · exact e.quiet i lo lt
    exact v.user.quiet i (by omega) hi
  · intro s
    have := fieldNat s (j := 720) (by decide)
    refine (read _ (by omega)).trans (e.load.trail.read _ _ (by omega) ?_)
    intro y hy
    unfold area at hy
    exact scheduleOff s (by omega) (by omega) (by omega)

private theorem resumeSelection {m j : Nat} (o : Ordinary r) (retHW : ReturnHardware r nxt)
    (sel : Selection r m slot nxt old stop ans) (toExit : ToTrapExit r m j nxt old ans ret) :
    ∃ l, Returned r (j+1) l nxt ∧ Resumed r m l nxt ans := by
  have same (i : Nat) (hi : i < 22) (ne : i ≠ 14) :
      frameWord r (j+1) i = D r m (row nxt i) 64 := by
    rw [toExit.image i hi,ite_eq_right ne]
  have cs := (same 18 (by decide) (by decide)).trans sel.cs
  have ss := (same 21 (by decide) (by decide)).trans sel.ss
  have ip : (frameWord r (j+1) 17).toNat < 2^47 := by
    rw [same 17 (by decide) (by decide)]; exact sel.rip
  have rsp : R r (j+1) 0 ≠ 0 → (frameWord r (j+1) 20).toNat < 2^47 := by
    intro ne
    rw [same 20 (by decide) (by decide)]
    apply sel.rsp
    intro eq
    apply ne
    rw [toExit.mode,eq]; rfl
  obtain ⟨l,v⟩ := returnUser o retHW toExit.jump.dest toExit.ptr toExit.stack cs ss ip rsp
  exact ⟨l,v,resume toExit v⟩

def Available (r : KernelRun) (k : Nat) (root : Word) (s next : Slot) :=
  ∀ l, Handoff r k l root s → ∃ old stop ans, Selection r l s next old stop ans

structure FaultReturn (r : KernelRun) (k l : Nat) (root : Word) (s next : Slot) : Prop where
  different : next ≠ s
  quiet : ∀ i, k ≤ i → i < l → NoIssue r i
  confined : GlobalConfinement (M r l)
  cpl : (stage r l).CPL = 3
  cr3 : (stage r l).CR3 = rootOf (some next)
  current : D r l 0x20d1f0 32 = key (some next)
  runnable : D r l (field next 688) 32 = 1
  status : D r l (field s 720) 32 = (faultSignal (D r k 0x123ffc8 64)).setWidth 32
  trace : ∃ m j old ans, Handoff r k m root s ∧ ToTrapExit r m j next old ans 0x20749b ∧
    Returned r (j+1) l next ∧ Resumed r m l next ans

theorem isr_fault_common (o : Ordinary r) (hw : Sched.Hardware r)
    (h : Reached r k root 0x207470) (ptr : R r k 4 = 0x123ffc8) (user : UserCS (D r k 0x123ffe0 64))
    (cur : D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val) (e : ExitReady r k root slot)
    (gc : GlobalConfinement (M r k)) (avail : Available r k root slot nxt)
    (retHW : ReturnHardware r nxt) : ∃ l, FaultReturn r k l root slot nxt := by
  obtain ⟨m,z⟩ := faultToScheduler o hw h ptr user cur e gc
  obtain ⟨old,stop,ans,sel⟩ := avail m z
  obtain ⟨j,toExit⟩ := scheduleToExit o hw z sel
  obtain ⟨l,v,out⟩ := resumeSelection o retHW sel toExit
  refine ⟨l,sel.different,?_,out.confined,out.cpl,out.cr3,out.current,out.runnable,
    (out.status slot).trans z.status,⟨m,j,old,ans,z,toExit,v,out⟩⟩
  intro i lo hi
  by_cases lt : i < m
  · exact z.quiet i lo lt
  exact out.quiet i (by omega) hi

theorem debugToRing3 (o : Ordinary r) (hw : Sched.Hardware r)
    (h : Reached r k root 0x2071f0) (ptr : R r k 4 = 0x121ffd8) (user : UserCS (D r k 0x121ffe0 64))
    (cur : D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val) (e : ExitReady r k root slot)
    (gc : GlobalConfinement (M r k)) (avail : Available r (k+19) root slot nxt)
    (retHW : ReturnHardware r nxt) :
    ∃ l, DebugEntry r k root ∧ FaultReturn r (k+19) l root slot nxt ∧
      D r l (field slot 720) 32 = 5 ∧ GlobalConfinement (M r l) ∧
      ∀ i, k ≤ i → i < l → NoIssue r i := by
  have stk : StackBacked (M r k) :=
    fun x lo hi => e.bank.ram x (.inr ⟨lo,by omega⟩)
  have d := isr_db_ist1 o h ptr stk user gc
  obtain ⟨l,f⟩ := isr_fault_common o hw d.dest d.rsp d.user
    ((stackRead d.flow _ _ (by decide)).trans cur) (e.stack d.flow (by decide))
    d.confined avail retHW
  refine ⟨l,d,f,?_,f.confined,?_⟩
  · rw [f.status,d.vec]; decide
  intro i lo hi
  by_cases lt : i < k+19
  · exact d.quiet i lo lt
  exact f.quiet i (by omega) hi

theorem badResumeToRing3 (o : Ordinary r) (hw : Sched.Hardware r)
    (h : Reached r k root 0x200d90) (ptr : R r k 4 = 0x123ff48)
    (top : Contains (M r k) 0x123ff48 0x2071d0) (di : R r k 7 = kstackTf)
    (cur : D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val) (e : ExitReady r k root slot)
    (gc : GlobalConfinement (M r k))
    (avail : ∀ m, BadResume r k m root 0x123ff48 kstackTf slot →
      ∃ old stop ans, Selection r m slot nxt old stop ans)
    (retHW : ReturnHardware r nxt) :
    ∃ m j l old ans, BadResume r k m root 0x123ff48 kstackTf slot ∧
      ToTrapExit r m j nxt old ans 0x2071d0 ∧ Returned r (j+1) l nxt ∧ Resumed r m l nxt ans ∧
      nxt ≠ slot ∧ D r l (field slot 720) 32 = 11 ∧ GlobalConfinement (M r l) ∧
      ∀ i, k ≤ i → i < l → NoIssue r i := by
  have stk : StackBacked (M r k) :=
    fun x lo hi => e.bank.ram x (.inr ⟨lo,by omega⟩)
  obtain ⟨m,z⟩ := trap_bad_resume o hw h ptr top (stk.space _ (by decide) (by decide)) di cur e gc
  have here : Sched.Here r m (rootOf none) 0x201f30 := ⟨z.dest,exitBank e z.frame (by decide)⟩
  have saved : Words (M r k) 0x123ff48 [0x2071d0] := ⟨top,True.intro⟩
  have ret := (z.frame.words saved (by decide)).first
  obtain ⟨old,stop,ans,sel⟩ := avail m z
  obtain ⟨j,toExit⟩ := scheduleFrom o hw here z.rsp ret z.di z.confined sel
    (by decide) 0xfffffee2 b2071d0 (by decide)
  obtain ⟨l,v,out⟩ := resumeSelection o retHW sel toExit
  refine ⟨m,j,l,old,ans,z,toExit,v,out,sel.different,(out.status slot).trans z.status,out.confined,?_⟩
  intro i lo hi
  by_cases lt : i < m
  · exact z.quiet i lo lt
  exact out.quiet i (by omega) hi

end JobChannel.HTTPS.Agent.Low.ExcEntry
