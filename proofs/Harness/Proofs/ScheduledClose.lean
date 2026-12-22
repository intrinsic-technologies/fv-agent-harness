import Harness.Proofs.ScheduledWrite
import Harness.Proofs.CloseDispatch

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Low Low.Dispatch Low.Trap Low.Sched Low.Channel Low.Exchange
open Pipes (Window Frames Waits Single actor fd sampleAt Tape)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart)
open _root_.JobChannel.HTTPS.Agent.Low (used)

variable {r : KernelRun} {k n i j l m t : Nat} {d : Harness.Pipe} {old : Option Slot}
  {b : Bool} {rv nr : Word}

structure WriterStart (r : KernelRun) (i : Nat) (d : Harness.Pipe) (old : Option Slot)
    (nr : Word) : Prop where
  reached : Reached r i (c6iMetalLayout.slotPml4 (actor d true)) 0x207070
  bank : Bank r i
  userRspWr : Writable (M r i) userRspAddr 8
  sysretHW : SysretHW (stage r i)
  roots : Roots r i (some (actor d true))
  owner : D r i 0x20d1f8 32 = key old
  running : D r i (field (actor d true) 688) 32 = 1
  reqNr : R r i 0 = nr
  reqFd : R r i 7 = num (fd d true).val

structure EpipeEntry (r : KernelRun) (k n : Nat) (d : Harness.Pipe) (old : Option Slot)
    : Prop extends WriterStart r (k+n) d old 1 where
  window : Window r k n d
  wire : PipeMapped (M r (k+n)) d true
  noReaders : pipeReaders (M r (k+n)) (bootPipe d) = 0
  mode : D r (k+n) (field (actor d true) 716) 32 = 0
  rip : (R r (k+n) 1).toNat < 2^47
  others : ∀ s : Slot, s ≠ actor d true →
    D r (k+n) (field s 688) 32 ≠ 1 ∧ D r (k+n) (field s 688) 32 ≠ 2

def parkedWord (r : KernelRun) (i : Nat) (d : Harness.Pipe) (j : Nat) :=
  D r i (row (actor d false) j) 64

structure EofEntry (r : KernelRun) (k n : Nat) (d : Harness.Pipe) (old : Option Slot)
    : Prop extends WriterStart r (k+n) d old 5 where
  window : Window r k n d
  tables : LiveTables (M r (k+n))
  writer : fdOfile (M r (k+n)) (actor d true) (fd d true) = (bootOfile d true).val + 1
  refs : ofileRefs (M r (k+n)) (bootOfile d true) = 1
  kind : ofileKind (M r (k+n)) (bootOfile d true) = 4
  link : ofileIdx (M r (k+n)) (bootOfile d true) = BitVec.ofNat 32 (bootPipe d).val
  readers : pipeReaders (M r (k+n)) (bootPipe d) = 1
  writers : pipeWriters (M r (k+n)) (bootPipe d) = 1
  empty : used r (k+n) d = 0
  wire : PipeMapped (M r (k+n)) d false
  blocked : D r (k+n) (field (actor d false) 688) 32 = 2
  readerRoot : D r (k+n) (field (actor d false) 728) 64 = rootOf (some (actor d false))
  mode : D r (k+n) (field (actor d false) 716) 32 = 0
  readNr : parkedWord r (k+n) d 14 = 0
  readFd : parkedWord r (k+n) d 9 = num (fd d false).val
  count : parkedWord r (k+n) d 11 ≠ 0
  cs : parkedWord r (k+n) d 18 = 0x2b
  ss : parkedWord r (k+n) d 21 = 0x23
  rip : (parkedWord r (k+n) d 17).toNat < 2^47
  others : ∀ s : Slot, s ≠ actor d true → s ≠ actor d false →
    D r (k+n) (field s 688) 32 ≠ 1 ∧ D r (k+n) (field s 688) 32 ≠ 2

namespace Closed
private def Side (d : Harness.Pipe) (b : Bool) (x : Word) :=
  b = true ∧ (FdSlotBytes (actor d true) (fd d true) x ∨
    OfileBytes (bootOfile d true) x ∨ WriterBytes (bootPipe d) x)

private def FrontMask (d : Harness.Pipe) (x : Word) :=
  TrapEntryMask x ∨ TfWrite (actor d true) x

private def BodyMask (d : Harness.Pipe) (b : Bool) (x : Word) :=
  StackPart 0x123ff18 x ∨ Side d b x

private def Total (d : Harness.Pipe) (b : Bool) (x : Word) :=
  TrapEntryMask x ∨ ProcWrite (actor d true) x ∨ Side d b x

private theorem sideBounds {x : Word} (h : Side d b x) :
    (0x20d210 + 912 * (actor d true).val + 776 ≤ x.toNat ∧
      x.toNat < 0x20d210 + 912 * (actor d true).val + 904) ∨
    (0x211d60 ≤ x.toNat ∧ x.toNat < 0x212960) ∨
    ((Pipes.base d).toNat + 8 ≤ x.toNat ∧ x.toNat < (Pipes.base d).toNat + 12) := by
  rcases h.2 with f | o | p
  · have := procFdBytes_bounds _ (fdSlotBytes_toProcFd _ _ f)
    left; omega
  · exact .inr (.inl (ofileBytes_toAll _ o))
  · unfold WriterBytes RangeMask at p
    rw [pipe8_toNat, pipeAddr_bootPipe] at p
    right; right; omega

private theorem pipeBounds (d : Harness.Pipe) :
    0x212960 ≤ (Pipes.base d).toNat ∧ (Pipes.base d).toNat + 4120 ≤ 0x222ae0 := by
  cases d <;> decide

private theorem safe {x : Word} (hx : remoteByte x) : ¬ Total d b x := by
  rintro (ht | hp | hs)
  · exact ht.offRemote hx
  · exact hp.offRemote hx
  · have := sideBounds hs
    have := pipeBounds d
    unfold remoteByte at hx
    omega

private theorem frontOff {x : Word} (h : FrontMask d x) :
    x.toNat ≥ 0x62a980 ∨
    ((tfBase (actor d true)).toNat ≤ x.toNat ∧ x.toNat < (tfBase (actor d true)).toNat + 176) :=
  h.imp (fun a => Nat.le_of_not_gt a.offLow) id

private theorem frontTables {x : Word} (h : TableBytes c6iMetalLayout x) : ¬ FrontMask d x :=
  fun hit => safe (b := false) (.inl h) (hit.imp_right (fun v => .inl v.toProc))

private structure Start (r : KernelRun) (i : Nat) (d : Harness.Pipe) : Prop where
  enter : Entering r (i+162) (c6iMetalLayout.slotPml4 (actor d true)) 0x208280 0x200cae 17
  bank : Bank r (i+162)
  rsp : R r (i+162) 4 = 0x123ff18
  rdi : R r (i+162) 7 = Pipes.process d true
  rbx : R r (i+162) 3 = kstackTf
  r15 : R r (i+162) 15 = num ((actor d true).val * 0x390)
  saved : Words (M r (i+162)) 0x123ff20 (dispatchSaved r (i+27) 0x2070b2)
  flow : Flow r i (i+162) (FrontMask d)
  copy : ∀ j, ∀ hj : j < 22, D r (i+162) (tfWord (actor d true) j) 64 =
    (entryTf r i)[j]'(by simp [entryTf]; exact hj)

private theorem enter (o : Ordinary r) (e : WriterStart r i d old nr) : Start r i d := by
  let s := actor d true
  obtain ⟨ent, fl, arg, ptr, words, _⟩ :=
    syscallEntry o e.reached e.userRspWr (bankStackBacked e.bank)
  have bank := bankFlow e.bank fl (fun _ hx hit => hit.offRemote (.inl hx))
  have cur : D r (i+27) 0x20d1f0 32 = key (some s) := by
    refine (flowMemLoadEq fl 0x20d1f0 32 (by decide) ?_).trans e.roots.current
    intro h hh ht
    exact ht.offLow (by rw [Pipes.small_add (by change 0x20d1f0 + h < 0x1600000; omega)]
                        change 0x20d1f0 + h < 0x62a980; omega)
  obtain ⟨start, sp, di, bx, _, v, saved, frame, copied⟩ :=
    dispatchEnter (depth := 16) o ent arg ⟨bankCurSlotBacked bank,curSlot_of_key s cur⟩
      (bankTfBacked bank) (bankProcTfWritable bank s) (by rw [ptr]; decide)
  rw [ptr] at sp saved frame
  have flow : Flow r i (i+162) (FrontMask d) :=
    (fl.allow fun _ => Or.inl).trans (frame.allow fun _ h => by
      rcases h with hs | ht
      · exact .inl (.inl ⟨hs.1, Nat.lt_of_lt_of_le hs.2 (by decide)⟩)
      · exact .inr ht)
  refine ⟨start, bankFlow e.bank flow (fun _ => frontTables), sp, di, bx, v, saved, flow, ?_⟩
  intro j hj
  exact (copied j hj).trans (wordsGet words (by simp [entryTf]; decide)
    (show j < (entryTf r i).length by simp [entryTf]; exact hj)).value

private theorem Start.read (a : Start r i d) (j : Nat) (hj : j < 22) :
    Backed (M r (i+162)) (tfWord (actor d true) j) 8 ∧
    D r (i+162) (tfWord (actor d true) j) 64 = (entryTf r i)[j]'(by simp [entryTf]; exact hj) :=
  ⟨bankTfWordBacked a.bank _ j hj, a.copy j hj⟩

private def ArgWord (r : KernelRun) (i : Nat) (d : Harness.Pipe) (j : Nat) (value : Word) :=
  Backed (M r i) (tfWord (actor d true) j) 8 ∧
  D r i (tfWord (actor d true) j) 64 = value

private theorem Start.args (a : Start r i d) (e : WriterStart r i d old nr) :
    ArgWord r (i+162) d 14 nr ∧ ArgWord r (i+162) d 9 (num (fd d true).val) ∧
    ArgWord r (i+162) d 10 (R r i 6) ∧ ArgWord r (i+162) d 11 (R r i 2) :=
  ⟨⟨(a.read 14 (by decide)).1, (a.copy 14 (by decide)).trans e.reqNr⟩,
   ⟨(a.read 9 (by decide)).1, (a.copy 9 (by decide)).trans e.reqFd⟩,
   a.read 10 (by decide), a.read 11 (by decide)⟩

private structure Ready (r : KernelRun) (i m : Nat) (d : Harness.Pipe) (b : Bool) (rv : Word) : Prop where
  enter : Entering r m (c6iMetalLayout.slotPml4 (actor d true)) 0x201f30 0x2070b2 21
  rdi : R r m 7 = kstackTf
  rsp : R r m 4 = 0x123ff48
  flow : Flow r i m (Total d b)
  running : D r m (field (actor d true) 688) 32 = 1
  image : ∀ j, ∀ hj : j < 22, D r m (row (actor d true) j) 64 =
    if j = 14 then rv else (entryTf r i)[j]'(by simp [entryTf]; exact hj)

private theorem bodyOff {x : Word} (h : BodyMask d b x) :
    (0x1200000 ≤ x.toNat ∧ x.toNat < 0x123ff18) ∨
    (0x20d210 + 912 * (actor d true).val + 776 ≤ x.toNat ∧ x.toNat < 0x222ae0) := by
  rcases h with hs | hs
  · exact .inl hs
  · have := sideBounds hs
    have := pipeBounds d
    right; omega

private theorem finish (o : Ordinary r) (e : WriterStart r i d old nr) (a : Start r i d)
    (dest : Reached r j (c6iMetalLayout.slotPml4 (actor d true)) 0x200cae)
    (sp : R r j 4 = 0x123ff20) (ax : R r j 0 = rv) (ne : rv ≠ kBlock)
    (keep : ∀ u, callee u → u ≠ 4 → R r j u = R r (i+162) u)
    (fl : Flow r (i+162) j (BodyMask d b)) :
    Ready r i (j+14) d b rv ∧ Flow r j (j+14) (ProcWrite (actor d true)) := by
  let s := actor d true
  have saved : Words (M r j) 0x123ff20 (dispatchSaved r (i+27) 0x2070b2) :=
    a.saved.above (fun y lo hi => fl.frame y (.inl hi) (fun hit => by
      have := bodyOff hit; change 0x123ff20 ≤ y.toNat at lo; omega))
  have bank := bankFlow a.bank fl (fun _ hx hit => by
    have := bodyOff hit; have := tableBytes_bounds hx; omega)
  have eq (x : Word) (size : Nat) (hi : x.toNat + size / 8 ≤ 0x20d210 + 912 * s.val + 692) :
      D r j x size = D r (i+162) x size := by
    apply flowMemLoadEq fl x size (by omega)
    intro u hu hit
    have := Pipes.small_add (a := x) (i := u) (by omega)
    have := bodyOff hit
    unfold s at hi; omega
  have state : D r j (stateAddr s) 32 = 1 := by
    have hs := stateAddr_val s
    have ht := tfBase_val s
    refine (eq _ _ (by omega)).trans ((flowMemLoadEq a.flow _ _ (by omega) ?_).trans ?_)
    · intro u hu hit
      have := Pipes.small_add (a := stateAddr s) (i := u) (by omega)
      have := frontOff hit
      change _ ∨ ((tfBase s).toNat ≤ _ ∧ _ < (tfBase s).toNat + 176) at this
      omega
    · rw [stateAddr_eq_field]; exact e.running
  obtain ⟨ent, exitFl, di, ptr, _, _, _, _, rax, run, tf⟩ :=
    dispatchExitNormal (slot := s) (depth := 16) (sp := 0x123ff48) o dest
      ((keep 15 (by decide) (by decide)).trans a.r15)
      ((keep 3 (by decide) (by decide)).trans a.rbx) sp ax ne saved
      ((bankStackBacked bank).space _ (by decide) (by decide)) (by decide)
      ⟨(bankStateWritable bank s).toBacked, state⟩ (bankProcTfWritable bank s 14 (by decide))
  have full : Flow r i (j+14) (Total d b) :=
    ((a.flow.allow fun _ h => h.imp_right (fun z => .inl z.toProc)).trans
      (fl.allow fun _ h => h.elim
        (fun z => .inl (.inl ⟨z.1,Nat.lt_of_lt_of_le z.2 (by decide)⟩))
        (fun z => .inr (.inr z)))).trans (exitFl.allow fun _ => .inr ∘ Or.inl)
  refine ⟨⟨ent,di,ptr,full,by rw [←stateAddr_eq_field]; exact run,?_⟩,exitFl⟩
  intro u hu
  rw [←tfWord_eq_row s hu]
  split
  · rename_i h; subst u; exact rax
  · rename_i h
    have := tfWord_val s hu
    have := tfBase_val s
    exact (tf u hu h).trans ((eq _ _ (by omega)).trans (a.copy u hu))

private theorem frontKeep (fl : Flow r i j (FrontMask d)) (x : Word) (size : Nat)
    (lo : 0x211d60 ≤ x.toNat) (hi : x.toNat + size/8 ≤ 0x222ae0) :
    D r j x size = D r i x size := by
  apply flowMemLoadEq fl x size (by omega)
  intro u hu hit
  have := Pipes.small_add (a := x) (i := u) (by omega)
  have := frontOff hit
  have := tfBase_val (actor d true)
  omega

private theorem zero32 {mem : Ram} {x : Word} (h : memLoad mem x 32 = 0) :
    ramReadU32 mem x = 0 := by
  apply UInt32.toNat_inj.mp
  rw [Pipes.bits,h]; rfl

private theorem Start.writerWire (a : Start r i d) (wire : PipeMapped (M r i) d true) :
    PipeMapped (M r (i+162)) d true := by
  refine mappedAgree wire (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
  · have bd := Pipes.descriptor_bound d true
    have ba := Pipes.small_add (a := Pipes.descriptorAt d true) (i := u) (by omega)
    exact a.flow.frame _ (.inl (by omega)) (by
      rintro (ht | hp)
      · exact ht.offLow (by omega)
      · exact hp.toProc.offDescriptor d true ⟨by omega,by omega⟩)
  · have ho := openAt_in_files d true u hu
    exact a.flow.frame _ (.inl (by omega)) (fun h => by
      have := frontOff h; have := tfBase_val (actor d true); omega)
  · have ho := peerAt_bounds d true hu
    exact a.flow.frame _ (.inl (by omega)) (fun h => by
      have := frontOff h; have := tfBase_val (actor d true); omega)

private theorem noReaderAt (fl : Flow r i j (FrontMask d)) (ov : Pipes.Over r j l)
    (noReaders : pipeReaders (M r i) (bootPipe d) = 0) :
    (sampleAt r l d).buffer.reader = false := by
  refine (readerEq ov.frame d).trans ?_
  have r0 := noReaders
  unfold pipeReaders at r0
  rw [pipeAddr_bootPipe] at r0
  have hr := (frontKeep fl (Pipes.base d + 4) 32 (by cases d <;> decide)
    (by cases d <;> decide)).trans r0
  change (ramReadU32 _ (Pipes.base d + 4) != 0) = false
  rw [zero32 hr]; rfl

private theorem writeBroken (o : Ordinary r) (e : EpipeEntry r k n d old) :
    Ready r (k+n) (k+n+234) d false broken ∧
    Reached r (k+n+214) (c6iMetalLayout.slotPml4 (actor d true)) 0x202849 ∧
    Still r (k+n+188) (k+n+220) ∧ NoCopyFromUser r (k+n+183) (k+n+220) := by
  let i := k+n
  have a := enter o e.toWriterStart
  have wire := a.writerWire e.wire
  obtain ⟨req,handle,addr,count⟩ := a.args e.toWriterStart
  obtain ⟨sys,keep,ov,_,jump⟩ := doSyscallToPipe (d := d) (wr := true)
    (addr := R r i 6) (asked := R r i 2) o
    ⟨a.enter.dest,a.enter.stack.limit (by decide),a.enter.low⟩ wire a.rdi
    req handle addr count
  have gone := noReaderAt a.flow ov e.noReaders
  have q := sys.retired o gone
  obtain ⟨fl, branch, tail, off⟩ := brokenFlow sys o gone
  have sp := (keep 4 (by decide)).trans a.rsp
  have both : Flow r (i+162) (i+220) (BodyMask d false) := by
    rw [sp] at fl
    rw [show reg (stage r (k+n+162)) 4 = 0x123ff18 from a.rsp] at jump
    exact (jump.trans fl).allow fun _ => Or.inl
  exact ⟨(finish o e.toWriterStart a q.dest (q.ptr.trans (congrArg (· + 8) sp))
    q.answer (by decide) (fun u h h4 => (q.saved u h h4).trans (keep u h)) both).1,branch,tail,off⟩

end Closed

structure WriterClosed (mem : Ram) (d : Harness.Pipe) : Prop where
  descriptor : fdOfile mem (actor d true) (fd d true) = 0
  flags : fdFlags mem (actor d true) (fd d true) = 0
  refs : ofileRefs mem (bootOfile d true) = 0
  kind : ofileKind mem (bootOfile d true) = 0
  readers : pipeReaders mem (bootPipe d) = 1
  writers : pipeWriters mem (bootPipe d) = 0

namespace Closed

private theorem closedMove {mem mem' : Ram} (h : WriterClosed mem d)
    (eq : ∀ x : Word, 0x20d210 ≤ x.toNat → x.toNat < 0x222ae0 →
      (∀ s : Slot, ¬ area (proc s) 744 x.toNat) → mem'[x]? = mem[x]?) :
    WriterClosed mem' d := by
  have keep (x : Word) (size : Nat) (lo : 0x20d210 ≤ x.toNat)
      (hi : x.toNat + size/8 ≤ 0x222ae0)
      (off : ∀ s : Slot, x.toNat + size/8 ≤ (proc s).toNat ∨ (proc s).toNat + 744 ≤ x.toNat) :
      memLoad mem' x size = memLoad mem x size := by
    apply loadEq
    intro u hu
    have := Pipes.small_add (a := x) (i := u) (by omega)
    exact eq _ (by omega) (by omega) fun s hit => by have := off s; unfold area at hit; omega
  have fdv := fdAddr_val (actor d true) (fd d true)
  have fv := fdFlagsAddr_val (actor d true) (fd d true)
  have fb := ofileAddr_bounds (bootOfile d true)
  have pb := pipeAddr_bounds (bootPipe d)
  have := ofile4_toNat (bootOfile d true)
  have := pipe4_toNat (bootPipe d)
  have := pipe8_toNat (bootPipe d)
  have hf := (fd d true).isLt
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold fdOfile
    rw [keep _ _ (by omega) (by omega) (by intro s; rw [procNat]; omega)]
    exact h.descriptor
  · exact (keep _ _ (by omega) (by omega) (by intro s; rw [procNat]; omega)).trans h.flags
  · exact (keep _ _ (by omega) (by omega) (by intro s; rw [procNat]; omega)).trans h.refs
  · exact (keep _ _ (by omega) (by omega) (by intro s; rw [procNat]; omega)).trans h.kind
  · exact (keep _ _ (by omega) (by omega) (by intro s; rw [procNat]; omega)).trans h.readers
  · exact (keep _ _ (by omega) (by omega) (by intro s; rw [procNat]; omega)).trans h.writers

private theorem closeStep (o : Ordinary r) (e : EofEntry r k n d old)
    (sys : Entering r j (c6iMetalLayout.slotPml4 (actor d true)) 0x202ac0 0x200cae 17)
    (rsp : reg (stage r j) 4 = 0x123ff18)
    (di : reg (stage r j) 7 = Pipes.process d true)
    (si : reg (stage r j) 6 = num (fd d true).val)
    (fl : Flow r (k+n) j (FrontMask d)) :
    SyscallResult r j (j+60) (c6iMetalLayout.slotPml4 (actor d true)) 0x200cae 0x123ff18 0
      (SysClosePipeMask 0x123ff18 (actor d true) (fd d true) (bootOfile d true) (bootPipe d)) ∧
    WriterClosed (M r (j+60)) d ∧
    Flow r j (j+60) (CloseWrites 0x123ff18 (actor d true) (fd d true) (bootOfile d true) (bootPipe d)) ∧
    WriterDrop r (j+49) (c6iMetalLayout.slotPml4 (actor d true)) (bootPipe d) := by
  let s := actor d true
  let idx := bootOfile d true
  let p := bootPipe d
  have live := e.tables.flow fl
  have hof : fdOfile (M r j) s (fd d true) = idx.val + 1 := by
    refine (fdReadPreserved_of_flow fl ?_).1.trans e.writer
    intro u hu hit
    have hv := fdAddr_val s (fd d true)
    have ht := tfBase_val s
    have := (fd d true).isLt
    have := Pipes.small_add (a := fdAddr s (fd d true)) (i := u) (by omega)
    have hx := frontOff hit
    unfold s at *; omega
  have ofb := ofileAddr_bounds idx
  have pp := pipeAddr_bounds p
  have refs : ofileRefs (M r j) idx = 1 :=
    (frontKeep fl (ofileAddr idx) 32 (by omega) (by omega)).trans e.refs
  have kind : ofileKind (M r j) idx = 4 :=
    (frontKeep fl (ofileAddr idx + 4) 32 (by rw [ofile4_toNat]; omega) (by rw [ofile4_toNat]; omega)).trans e.kind
  have link : ofileIdx (M r j) idx = BitVec.ofNat 32 p.val :=
    (frontKeep fl (ofileAddr idx + 8) 32 (by rw [ofile8_toNat]; omega) (by rw [ofile8_toNat]; omega)).trans e.link
  have rd : pipeReaders (M r j) p = 1 :=
    (frontKeep fl (pipeAddr p + 4) 32 (by rw [pipe4_toNat]; omega) (by rw [pipe4_toNat]; omega)).trans e.readers
  have wr : pipeWriters (M r j) p = 1 :=
    (frontKeep fl (pipeAddr p + 8) 32 (by rw [pipe8_toNat]; omega) (by rw [pipe8_toNat]; omega)).trans e.writers
  have space : Space (M r j) 0x123ff18 5 := by
    have h := sys.stack.free.limit (depth := 5) (by decide); rwa [rsp] at h
  have top : Contains (M r j) 0x123ff18 0x200cae := by
    have h := sys.stack.words.first; rwa [rsp] at h
  have step := sys_close_pipe_w o sys.dest rsp top space sys.low live di si hof refs kind link
  dsimp only at step
  rw [rd,wr,show pipeWSteps 1 1 = 34 by decide] at step
  obtain ⟨res,hfd,hflags,hrefs,hkind,hrd,hwr,_⟩ := step
  have cl : WriterClosed (M r (j+60)) d := ⟨hfd,hflags,hrefs,hkind,hrd,hwr⟩
  obtain ⟨sharp,drop⟩ := closeWriterFlow o sys.dest rsp top space sys.low live di si hof refs kind link rd wr
  exact ⟨res,cl,sharp,drop⟩

private theorem close (o : Ordinary r) (e : EofEntry r k n d old) :
    Ready r (k+n) (k+n+257) d true 0 ∧ WriterClosed (M r (k+n+257)) d ∧
    WriterDrop r (k+n+232) (c6iMetalLayout.slotPml4 (actor d true)) (bootPipe d) := by
  let i := k+n
  have a := enter o e.toWriterStart
  obtain ⟨req,handle,addr,count⟩ := a.args e.toWriterStart
  obtain ⟨sys,di,si,sp,keep,jump⟩ := doSyscallClose (d := d) (depth := 16)
    (addr := R r i 6) (asked := R r i 2) o a.enter a.rdi
    req handle addr count
  have rsp := sp.trans a.rsp
  have jump' : Flow r (i+162) (i+183) (StackPart 0x123ff18) := by
    rwa [show reg (stage r (i+162)) 4 = 0x123ff18 from a.rsp] at jump
  have fl : Flow r i (i+183) (FrontMask d) :=
    a.flow.trans (jump'.allow fun _ h => .inl (.inl ⟨h.1, Nat.lt_of_lt_of_le h.2 (by decide)⟩))
  obtain ⟨res,cl,sharp,drop⟩ := closeStep o e sys rsp di si fl
  have both : Flow r (i+162) (i+243) (BodyMask d true) :=
    (jump'.allow fun _ => Or.inl).trans (sharp.allow fun _ h => h.imp_right fun z => ⟨rfl,z⟩)
  have ready := finish o e.toWriterStart a res.dest res.rsp res.rax (by decide)
    (fun u h h4 => (res.callee u h h4).trans (keep u h)) both
  refine ⟨ready.1,closedMove cl ?_,drop⟩
  intro x _ hi off
  apply ready.2.frame x (.inl (by omega))
  intro hp
  apply off (actor d true)
  unfold area; rw [procNat]; have := tfBase_val (actor d true); unfold ProcWrite at hp; omega

private theorem Ready.fieldKeep (a : Ready r i m d b rv) (s : Slot) (off bits : Nat)
    (bound : off + bits/8 ≤ 776)
    (miss : s ≠ actor d true ∨ off + bits/8 ≤ 512 ∨ 692 ≤ off) :
    D r m (field s off) bits = D r i (field s off) bits := by
  have ha := fieldNat s (show off ≤ 912 by omega)
  have ht := tfBase_val (actor d true)
  have hp := pipeBounds d
  apply flowMemLoadEq a.flow _ _ (by omega)
  intro u hu hit
  have := Pipes.small_add (a := field s off) (i := u) (by omega)
  rcases hit with h | h | h
  · exact h.offLow (by omega)
  · unfold ProcWrite at h
    by_cases eq : s = actor d true
    · subst s; simp only [ne_eq,not_true_eq_false,false_or] at miss; omega
    · have ne : s.val ≠ (actor d true).val := fun v => eq (Fin.ext v)
      omega
  · have := sideBounds h; omega

private theorem Ready.globals (a : Ready r i m d b rv) (x : Word)
    (hi : x.toNat + 4 ≤ 0x20d210) : D r m x 32 = D r i x 32 := by
  apply flowMemLoadEq a.flow _ _ (by omega)
  intro u hu hit
  have := Pipes.small_add (a := x) (i := u) (by omega)
  rcases hit with h | h | h
  · exact h.offLow (by omega)
  · exact h.offLayout (by omega)
  · have := sideBounds h; have := pipeBounds d; omega

private theorem Ready.launch {nxt : Slot} {ans : Option Word} {stop : Nat} {post : Nat → Nat → Prop}
    (a : Ready r i m d b rv) (o : Ordinary r) (hw : Hardware r)
    (e : WriterStart r i d old nr) (cr : D r i (field nxt 728) 64 = rootOf (some nxt))
    (plan : Plan r m (some (actor d true)) stop nxt ans post) :
    ∃ l, Loaded r m l 0x123ff48 kstackTf 0x2070b2 (some (actor d true)) old nxt ans post := by
  have bank := bankFlow e.bank a.flow (fun _ hx => safe (.inl hx))
  have top := a.enter.stack.words.first
  rw [show reg (stage r m) 4 = 0x123ff48 from a.rsp] at top
  have roots : Roots r m (some (actor d true)) :=
    ⟨(a.globals _ (by decide)).trans e.roots.current,
      (a.fieldKeep (actor d true) 728 64 (by decide) (by right; right; decide)).trans e.roots.prev,
      (a.fieldKeep 0 728 64 (by decide) (by right; right; decide)).trans e.roots.service⟩
  exact scheduleAndLoad o hw ⟨a.enter.dest,bank⟩ a.rsp room_kstack top (by decide)
    a.rdi dest_kstack roots ((a.globals _ (by decide)).trans e.owner)
    ((a.fieldKeep nxt 728 64 (by decide) (by right; right; decide)).trans cr) plan

private theorem Ready.readerWire (a : Ready r i m d true 0) (h : PipeMapped (M r i) d false) :
    PipeMapped (M r m) d false := by
  have descEq (u : Nat) (hu : u < 4) :
      (M r m)[Pipes.descriptorAt d false + BitVec.ofNat 64 u]? =
      (M r i)[Pipes.descriptorAt d false + BitVec.ofNat 64 u]? := by
    have hd := descriptorAt_in_fds d false u hu
    unfold area at hd; rw [fieldNat _ (by decide)] at hd
    have bd := Pipes.descriptor_bound d false
    have ba := Pipes.small_add (a := Pipes.descriptorAt d false) (i := u) (by omega)
    apply a.flow.frame _ (.inl (by omega))
    rintro (ht | hp | hs)
    · exact ht.offLow (by omega)
    · exact hp.offDescriptor d false ⟨by omega,by omega⟩
    · have ne : (actor d false).val ≠ (actor d true).val := fun v => actor_ne d (Fin.ext v)
      have := sideBounds hs; have := pipeBounds d; omega
  have fileEq (u : Nat) (hu : u < 24) :
      (M r m)[Pipes.openAt d false + BitVec.ofNat 64 u]? =
      (M r i)[Pipes.openAt d false + BitVec.ofNat 64 u]? := by
    have bd := openAt_in_files d false u hu
    have ne : bootOfile d false ≠ bootOfile d true := by cases d <;> decide
    have disj := ofileAddr_disjoint ne
    rw [ofileAddr_bootOfile d false] at disj
    have ob : (Pipes.openAt d false).toNat + 24 ≤ 0x212960 := by cases d <;> decide
    have ba := Pipes.small_add (a := Pipes.openAt d false) (i := u) (by omega)
    apply a.flow.frame _ (.inl (by omega))
    rintro (ht | hp | ⟨_,hf | ho | hw⟩)
    · exact ht.offLow (by omega)
    · have := hp.bounds; omega
    · have := procFdBytes_bounds _ (fdSlotBytes_toProcFd _ _ hf); omega
    · unfold OfileBytes RangeMask at ho; omega
    · unfold WriterBytes RangeMask at hw
      rw [pipe8_toNat,pipeAddr_bootPipe] at hw; have := pipeBounds d; omega
  have rt : Pipes.Routed (M r m) d false := by
    have desc : ramReadU32 (M r m) (Pipes.descriptorAt d false) =
        ramReadU32 (M r i) (Pipes.descriptorAt d false) :=
      Pipes.word_congr fun j hj => congrArg (fun o : Option UInt8 => o.getD 0) (descEq j hj)
    have file (off : Nat) (ho : off + 4 ≤ 24) :
        ramReadU32 (M r m) (Pipes.openAt d false + BitVec.ofNat 64 off) =
        ramReadU32 (M r i) (Pipes.openAt d false + BitVec.ofNat 64 off) := by
      apply Pipes.word_congr
      intro j hj
      rw [BitVec.add_assoc, ←BitVec.ofNat_add]
      exact congrArg (fun o : Option UInt8 => o.getD 0) (fileEq (off+j) (by omega))
    refine ⟨by rw [desc]; exact h.number, ?_, ?_⟩
    · exact (congrArg UInt32.toNat (file 4 (by decide))).trans h.kind
    · exact (congrArg UInt32.toNat (file 8 (by decide))).trans h.channel
  have keep {x : Word} {u : Nat} (rd : Backed (M r i) x u) (bound : x.toNat + u ≤ 0x1600000) : Backed (M r m) x u :=
    ⟨rd.lo, rd.hi, fun j hj => a.flow.live _ (.inl (by rw [rd.addr hj]; omega)) (rd.live j hj)⟩
  exact ⟨rt,keep h.slot (by cases d <;> decide),keep h.kindBytes (by cases d <;> decide),
    keep h.linkBytes (by cases d <;> decide),keep h.peer (by cases d <;> decide)⟩

end Closed

def RingFrame (r : KernelRun) (i t : Nat) (d : Harness.Pipe) (closing : Bool) :=
  ∀ j, i ≤ j → j < t → ∀ x : Word, 0x212960 ≤ x.toNat → x.toNat < 0x62a980 →
    (closing = true → ¬ WriterBytes (bootPipe d) x) → (M r (j+1))[x]? = (M r j)[x]?

namespace Closed

private theorem Ready.frame (a : Ready r i m d b rv) : RingFrame r i m d b := by
  intro j lo hi x xlo xhi off
  apply a.flow.tick j lo hi x (by omega)
  rintro (ht | hp | ⟨hb,hf | ho | hw⟩)
  · exact ht.offLow xhi
  · have := hp.bounds; omega
  · have := procFdBytes_bounds _ (fdSlotBytes_toProcFd _ _ hf); omega
  · have := ofileBytes_toAll _ ho; unfold AllOfileBytes at this; omega
  · exact off hb hw

private theorem ringOff (d e : Harness.Pipe) (x : Word)
    (lo : (Pipes.base e).toNat ≤ x.toNat) (hi : x.toNat < (Pipes.base e).toNat + 4120)
    (away : x.toNat < (Pipes.base e).toNat + 8 ∨ (Pipes.base e).toNat + 12 ≤ x.toNat) :
    ¬ WriterBytes (bootPipe d) x := by
  intro hit
  unfold WriterBytes RangeMask at hit
  rw [pipe8_toNat,pipeAddr_bootPipe] at hit
  by_cases h : d = e
  · subst d; omega
  · have := Pipes.ordered h; omega

private theorem stationary (fr : RingFrame r i t d b) (lo : i ≤ j) (hi : j < t)
    (e : Harness.Pipe) : Pipes.Stationary r j e := by
  have bd := pipeBounds e
  have count := Pipes.countVal e
  have byte (x : Word) (a : (Pipes.base e).toNat ≤ x.toNat) (z : x.toNat < (Pipes.base e).toNat + 4120)
      (miss : x.toNat < (Pipes.base e).toNat + 8 ∨ (Pipes.base e).toNat + 12 ≤ x.toNat) :
      ramReadByte (M r (j+1)) x = ramReadByte (M r j) x :=
    congrArg (fun w : Option UInt8 => w.getD 0)
      (fr j lo hi x (by omega) (by omega) (fun _ => ringOff d e x a z miss))
  constructor
  · exact congrArg (fun w : UInt32 => w == 1) (Pipes.word_congr fun u hu => by
      have := Pipes.small_add (a := Pipes.base e) (i := u) (by omega)
      exact byte _ (by omega) (by omega) (by omega))
  · exact congrArg UInt32.toNat (Pipes.word_congr fun u hu => by
      have := Pipes.small_add (a := Pipes.base e + 16) (i := u) (by omega)
      exact byte _ (by omega) (by omega) (by omega))
  · intro u hu
    have := Pipes.cellVal e hu; unfold Harness.chunkMax at hu
    exact byte _ (by omega) (by omega) (by omega)

private theorem waits (fr : RingFrame r (k+n) (k+t) d b) (order : n ≤ t)
    (quiet : ∀ j, k+n ≤ j → j < k+t → NoIssue r j) (start : Frames r k n) :
    Waits r k n t := by
  have walk (l : Nat) (lo : n ≤ l) (hi : l ≤ t) : Waits r k n l := by
    induction lo with
    | refl => exact .refl start
    | @step j le ih =>
      have prior := ih (by omega)
      have := prior.order
      exact prior.add (.of_all prior.frames (stationary fr (j := k+j) (by omega) (by omega)))
        (quiet _ (by omega) (by omega))
  exact walk t order (Nat.le_refl _)

private theorem Ready.empty (a : Ready r i m d true 0) (h : used r i d = 0) : used r m d = 0 := by
  have walk (l : Nat) (lo : i ≤ l) (hi : l ≤ m) : used r l d = 0 := by
    induction lo with
    | refl => exact h
    | @step j le ih => exact (stationary a.frame le hi d).used.trans (ih (by omega))
  exact walk m a.flow.order (Nat.le_refl _)

private theorem Ready.readerImage (a : Ready r i m d true 0) (u : Nat) (hu : u < 22) :
    D r m (row (actor d false) u) 64 = parkedWord r i d u :=
  a.fieldKeep _ _ _ (by omega) (.inl (actor_ne d))

private theorem retry (o : Ordinary r) (e : EofEntry r k n d old)
    (a : Ready r (k+n) m d true 0) (cl : WriterClosed (M r m) d) (root : Word) :
    Callback r m root (actor d false) 0 (fun i j => Trail r i j stackByte) := by
  intro i sp tr here di ptr room top _
  let reader := actor d false
  have low : Pipes.Static (M r i) (M r m) :=
    fun x hx => tr.byte _ (.inl (by omega)) (fun h => by have := h.1; omega)
  have wire := (a.readerWire e.wire).over low
  have area0 : Pipes.Area (M r m) d :=
    fun x hx => a.flow.live x (.inl hx.bounds.2) (e.window.area x hx)
  have free : Space (M r i) sp 19 := by
    have mkSpace (depth : Nat) (x : Word) (lo : stackFloor + 8 * depth ≤ x.toNat)
        (hi : x.toNat ≤ 0x1600000) : Space (M r i) x depth := by
      induction depth generalizing x with
      | zero => exact True.intro
      | succ depth ih =>
        have := sub8_toNat (a := x) (by omega)
        exact ⟨here.bank.cell (by omega) (by omega), ih (x - 8) (by omega) (by omega)⟩
    have := room.floor; have := room.hi
    exact mkSpace 19 sp (by omega) (by omega)
  change reg (stage r i) 4 = sp at ptr
  have ent : Entering r i root 0x208280 0x20858a 19 :=
    ⟨here.dest, ⟨ptr ▸ free, ptr ▸ ⟨top, True.intro⟩⟩, by decide⟩
  have eq (u : Nat) (hu : u < 22) :
      D r i (tfWord reader u) 64 = parkedWord r (k+n) d u := by
    rw [tfWord_eq_row reader hu]
    exact (tr.read _ _ (by rw [rowNat reader hu]; omega) (fun y hy hs => by
      unfold area at hy; rw [rowNat reader hu] at hy; have := hs.1; omega)).trans (a.readerImage u hu)
  obtain ⟨sys,keep,ov,_,jump⟩ := doSyscallToPipe (d := d) (wr := false)
    (addr := parkedWord r (k+n) d 10) (asked := parkedWord r (k+n) d 11) o ent wire di
    ⟨bankTfWordBacked here.bank reader 14 (by decide), (eq 14 (by decide)).trans e.readNr⟩
    ⟨bankTfWordBacked here.bank reader 9 (by decide), (eq 9 (by decide)).trans e.readFd⟩
    ⟨bankTfWordBacked here.bank reader 10 (by decide), eq 10 (by decide)⟩
    ⟨bankTfWordBacked here.bank reader 11 (by decide), eq 11 (by decide)⟩
  have area := ov.frame.area (low.area area0)
  have empty : used r (i+21) d = 0 :=
    (ov.frame.used d).trans ((low.used d).trans (a.empty e.empty))
  have gone : (sampleAt r (i+21) d).buffer.writer = false := by
    refine (writerEq ov.frame d).trans ((writerEq low d).trans ?_)
    have h := cl.writers
    unfold pipeWriters at h; rw [pipeAddr_bootPipe] at h
    change (ramReadU32 _ (Pipes.base d + 8) != 0) = false
    rw [zero32 h]; rfl
  have q := sys.emptyRead o e.count area empty
  have fl := emptyReadFlow sys o e.count area empty
  have sp0 : reg (stage r i) 4 = sp := ptr
  rw [keep 4 (by decide), sp0] at fl
  rw [sp0] at jump
  have total := jump.trans fl
  have bank := bankFlow here.bank total (fun _ hx h => by
    have := tableBytes_bounds hx; have := h.2; have := room.hi; omega)
  have st : Trail r i (i+73) stackByte :=
    flowToTrail total (fun _ hs => stackBound room.hi _ hs)
  refine ⟨i+73, ⟨⟨⟨q.dest,bank⟩, flowToTrail total (fun _ hs => .inl hs)⟩,
    q.ptr.trans (congrArg (· + 8) ((keep 4 (by decide)).trans sp0)),?_,
    fun u h h4 => (q.saved u h h4).trans (keep u h)⟩,st⟩
  rw [show R r (i+73) 0 = _ from q.answer,gone]; rfl

private theorem readerPlan (o : Ordinary r) (e : EofEntry r k n d old)
    (a : Ready r (k+n) m d true 0) (cl : WriterClosed (M r m) d) :
    Plan r m (some (actor d true)) (rrDist (actor d true) (actor d false))
      (actor d false) (some 0) (fun i j => Trail r i j stackByte) := by
  have ne := (actor_ne d).symm
  refine ⟨rrDist_lt _ _, rrDist_hit _ _ ne, ?_,
    (a.fieldKeep _ 688 32 (by decide) (.inl (actor_ne d))).trans e.blocked,
    by decide, retry o e a cl _⟩
  intro u hu
  obtain ⟨nw,nr⟩ := rrDist_miss _ _ ne u hu
  have hs := e.others _ nw nr
  rw [Miss, a.fieldKeep _ 688 32 (by decide) (.inl nw)]
  exact ⟨hs.1, fun blk => absurd blk hs.2⟩

private theorem writerPlan (e : EpipeEntry r k n d old) (a : Ready r (k+n) m d false broken) :
    Plan r m (some (actor d true)) 15 (actor d true) none (fun i j => Trail r i j stackByte) := by
  have hit : ∀ x : Slot, candidate (some x) 15 = x := by decide +kernel
  have miss : ∀ x : Slot, ∀ u : Slot, u.val < 15 → candidate (some x) u.val ≠ x := by decide +kernel
  refine ⟨by decide, hit _, ?_, a.running⟩
  intro u hu
  have ne : candidate (some (actor d true)) u ≠ actor d true := miss (actor d true) ⟨u,by omega⟩ hu
  have hs := e.others _ ne
  rw [Miss, a.fieldKeep _ 688 32 (by decide) (.inl ne)]
  exact ⟨hs.1, fun blk => absurd blk hs.2⟩

private theorem priv {ans : Option Word} {nxt : Slot}
    (h : Loaded r m l 0x123ff48 kstackTf 0x2070b2 (some (actor d true)) old nxt ans
      (fun i j => Trail r i j stackByte)) :
    Trail r m l privateData := by
  cases ans with
  | none =>
    exact h.trail.widen fun _ hy => by
      rcases possibleSchedule (room_kstack.weaken (by decide)) dest_kstack hy with hp | ⟨bad,_⟩
      · exact hp
      · cases bad
  | some v =>
    obtain ⟨_,_,_,_,_,pre,call,post⟩ := h.retry rfl
    exact ((pre.trans call).widen fun _ => Or.inl).trans post

end Closed

def savedIndex (u : BitVec 5) : Nat :=
  match u.toNat with
  | 0 => 14 | 1 => 12 | 2 => 11 | 3 => 13 | 4 => 20 | 5 => 8 | 6 => 10 | 7 => 9
  | v => 15 - v

def writerWord (r : KernelRun) (i : Nat) (j : Nat) : Word :=
  (entryTf r i)[j]?.getD 0

structure CloseReturn (r : KernelRun) (k n t : Nat) (d : Harness.Pipe) (closing : Bool)
    (nxt : Slot) (rv : Word) (tf : Nat → Word) : Prop where
  order : n < t
  covered : r.Covered (k+t)
  quiet : ∀ j, k+n ≤ j → j < k+t → NoIssue r j
  cpl3 : (stage r (k+t)).CPL = 3
  cr3 : (stage r (k+t)).CR3 = c6iMetalLayout.slotPml4 nxt
  flatCS : FlatCode64 (stage r (k+t)).CS
  rip : (stage r (k+t)).RIP = tf 17
  rax : R r (k+t) 0 = rv
  regs : ∀ u : BitVec 5, u.toNat < 16 → u ≠ 0 → u ≠ 1 → u ≠ 11 →
    R r (k+t) u = tf (savedIndex u)
  high : High (M r (k+t)) (M r (k+n))
  ring : RingFrame r (k+n) (k+t) d closing
  idle : Waits r k n t
  window : Window r k t d

structure EofResult (r : KernelRun) (k n t : Nat) (d : Harness.Pipe) : Prop
    extends CloseReturn r k n t d true (actor d false) 0 (parkedWord r (k+n) d) where
  closed : WriterClosed (M r (k+t)) d
  drop : WriterDrop r (k+n+232) (c6iMetalLayout.slotPml4 (actor d true)) (bootPipe d)
  dropped : n+232 < t
  empty : used r (k+t) d = 0
  allocated : (sampleAt r (k+t) d).allocated = true
  readFd : parkedWord r (k+n) d 9 = num (fd d false).val
  readNr : parkedWord r (k+n) d 14 = 0
  count : parkedWord r (k+n) d 11 ≠ 0

structure EpipeResult (r : KernelRun) (k n t : Nat) (d : Harness.Pipe) : Prop
    extends CloseReturn r k n t d false (actor d true) 0xffffffffffffffe0#64 (writerWord r (k+n)) where
  returned : n+220 < t
  branch : Reached r (k+n+214) (c6iMetalLayout.slotPml4 (actor d true)) 0x202849
  readOnly : Still r (k+n+188) (k+n+220)
  noCopy : NoCopyFromUser r (k+n+183) (k+n+220)
  writeFd : R r (k+n) 7 = num (fd d true).val
  writeNr : R r (k+n) 0 = 1
  noReaders : pipeReaders (M r (k+t)) (bootPipe d) = 0

namespace Closed
private theorem regCases (u : BitVec 5) (lt : u.toNat < 16) (h0 : u ≠ 0) (h1 : u ≠ 1)
    (h11 : u ≠ 11) :
    u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨
    u = 10 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 := by
  have all : ∀ j : BitVec 5, j.toNat < 16 → j ≠ 0 → j ≠ 1 → j ≠ 11 →
      j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
      j = 10 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by decide +kernel
  exact all u lt h0 h1 h11

private theorem ringEq (fr : RingFrame r i t d b) (le : i ≤ t) (x : Word)
    (lo : 0x212960 ≤ x.toNat) (hi : x.toNat < 0x62a980)
    (miss : b = true → ¬ WriterBytes (bootPipe d) x) :
    (M r t)[x]? = (M r i)[x]? := by
  have loop (u : Nat) (h : i ≤ u) (hu : u ≤ t) : (M r u)[x]? = (M r i)[x]? := by
    induction h with
    | refl => rfl
    | @step j hj ih => exact (fr j hj hu x lo hi miss).trans (ih (by omega))
  exact loop t le (Nat.le_refl _)

private theorem window (w : Window r k n d) (idle : Waits r k n t)
    (fr : RingFrame r (k+n) (k+t) d b) : Window r k t d := by
  have bound := pipeBounds d
  have le := Nat.add_le_add_left idle.order k
  have head : (Pipes.slot r k t d).buffer.head = (Pipes.slot r k n d).buffer.head := by
    have := Pipes.headVal d
    exact congrArg UInt32.toNat (Pipes.word_congr fun j hj => by
      have := Pipes.small_add (a := Pipes.base d + 12) (i := j) (by omega)
      exact congrArg (fun o : Option UInt8 => o.getD 0)
        (ringEq fr le _ (by omega) (by omega) (fun _ => ringOff d d _ (by omega) (by omega) (by omega))))
  refine ⟨idle.frames, idle.live w.live, w.sync.move idle head, ?_⟩
  intro x hx
  have bd := region_disjoint_low hx
  have away : ¬ WriterBytes (bootPipe d) x := by
    unfold WriterBytes RangeMask
    rw [pipe8_toNat, pipeAddr_bootPipe]
    rcases hx with h | h <;> omega
  rw [ringEq fr le x bd.1 bd.2 (fun _ => away)]
  exact w.area x hx

private theorem land {nxt : Slot} {ans : Option Word} {v : Word} {tf : Nat → Word}
    (o : Ordinary r) (e : WriterStart r (k+n) d old nr) (w : Window r k n d)
    (a : Ready r (k+n) m d b rv)
    (load : Loaded r m l 0x123ff48 kstackTf 0x2070b2 (some (actor d true)) old nxt ans
      (fun i j => Trail r i j stackByte))
    (mode : D r (k+n) (field nxt 716) 32 = 0)
    (image : ∀ j < 22, (if j = 14 then ans.getD (D r m (row nxt j) 64) else D r m (row nxt j) 64) =
      if j = 14 then v else tf j)
    (cs : tf 18 = 0x2b) (ss : tf 21 = 0x23) (pc : (tf 17).toNat < 2^47) :
    ∃ t, CloseReturn r k n t d b nxt v tf ∧ m < k+t ∧
      (WriterClosed (M r m) d → WriterClosed (M r (k+t)) d) := by
  have tr := priv load
  have jmp := syscallReturnJmp o load.atEnd.dest
  have rsp : R r (l+1) 4 = kstackTf := (jmp.regs 4).trans (load.ptr.trans (by decide))
  have ax : reg (stage r (l+1)) 0 = 0 := by
    have md : reg (stage r l) 0 = _ := load.mode
    rw [jmp.regs 0, md, a.fieldKeep nxt 716 32 (by decide) (by right; right; decide), mode]; rfl
  have bank := load.atEnd.bank.same jmp.below jmp.high.ram
  have ctrl := ((KeptControls.ofFixed a.flow.fixed).trans tr.ctrl).trans (KeptControls.ofFixed jmp.high.fixed)
  have saved (j : Nat) (hj : j < 22) :
      memLoad (M r (l+1)) (kstackTf + num (8*j)) 64 = if j = 14 then v else tf j := by
    have hk : kstackTf.toNat = 0x123ff50 := rfl
    have hp : (kstackTf + num (8*j)).toNat = 0x123ff50 + 8*j := by
      unfold num; rw [Pipes.small_add (by omega),hk]
    have h1 := stillMemLoadEq jmp.still (kstackTf + num (8*j)) 64 (by omega)
    exact h1.trans ((load.entryImage j hj).trans (image j hj))
  obtain ⟨u,rip,rsp',rax,rbx,_,rdx,rsi,rdi,rbp,r8,r9,r10,_,r12,r13,r14,r15,_,_⟩ :=
    trapExitSysretq o jmp.dest rsp ax (bankStackBacked bank) (sysretHWOfKept e.sysretHW ctrl)
      ((saved 18 (by decide)).trans cs) ((saved 21 (by decide)).trans ss)
      (by rw [show memLoad _ _ _ = _ from saved 17 (by decide)]; exact pc)
  have lo := a.flow.order
  have mid := tr.order
  let t := l+32-k
  have endEq : k+t = l+1+31 := by omega
  have fin : n < t := by omega
  have quiet : ∀ j, k+n ≤ j → j < k+t → NoIssue r j := by
    intro j h1 h2
    by_cases hm : j < m
    · exact a.flow.quiet j h1 hm
    by_cases hl : j < l
    · exact tr.quiet j (by omega) hl
    by_cases hj : j = l
    · subst j; exact jmp.quiet
    exact u.quiet j (by omega) (by omega)
  have fr : RingFrame r (k+n) (k+t) d b := by
    intro j h1 h2 x xl xh off
    by_cases hm : j < m
    · exact a.frame j h1 hm x xl xh off
    by_cases hl : j < l
    · exact tr.tick j (by omega) hl x (by omega) (fun h => by have := privateBounds h; omega)
    by_cases hj : j = l
    · subst j; exact jmp.below x (by omega)
    exact u.tick j (by omega) (by omega) x (by omega) id
  have wt := waits fr (Nat.le_of_lt fin) quiet w.frames
  have high : High (M r (k+t)) (M r (k+n)) := by
    rw [endEq]
    intro x hx
    exact (u.frame x (.inr hx) id).trans ((jmp.high.ram x hx).trans
      ((tr.high (fun _ hit => by have := privateBounds hit; omega) x hx).trans
        (a.flow.frame x (.inr hx) (safe hx))))
  refine ⟨t, ⟨fin,by rw [endEq]; exact u.covered,quiet,
    by rw [endEq]; exact u.cpl3,by rw [endEq]; exact u.cr3,
    by rw [endEq]; exact u.flatCS,by rw [endEq]; exact rip.trans (saved 17 (by decide)),
    by rw [endEq]; exact rax.trans (saved 14 (by decide)),?_,high,fr,wt,window w wt fr⟩,by omega,?_⟩
  · intro g h h0 h1 h11
    rw [endEq]
    rcases regCases g h h0 h1 h11 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact rdx.trans (saved 11 (by decide))
    · exact rbx.trans (saved 13 (by decide))
    · exact rsp'.trans (saved 20 (by decide))
    · exact rbp.trans (saved 8 (by decide))
    · exact rsi.trans (saved 10 (by decide))
    · exact rdi.trans (saved 9 (by decide))
    · exact r8.trans (saved 7 (by decide))
    · exact r9.trans (saved 6 (by decide))
    · exact r10.trans (saved 5 (by decide))
    · exact r12.trans (saved 3 (by decide))
    · exact r13.trans (saved 2 (by decide))
    · exact r14.trans (saved 1 (by decide))
    · exact r15.trans (saved 0 (by decide))
  · intro cl
    rw [endEq]
    refine closedMove cl (fun x xl xh off => ?_)
    refine (u.frame x (.inl (by omega)) id).trans ((jmp.below x (by omega)).trans (tr.byte x (.inl (by omega)) ?_))
    rintro (h | h | ⟨s,h⟩)
    · omega
    · omega
    · exact off s h

end Closed

open Closed

theorem scheduledCloseEof (o : Ordinary r) (hw : Hardware r) (e : EofEntry r k n d old) :
    ∃ t, EofResult r k n t d := by
  obtain ⟨a,cl,drop⟩ := Closed.close o e
  obtain ⟨l,load⟩ := a.launch o hw e.toWriterStart e.readerRoot (readerPlan o e a cl)
  obtain ⟨t,out,bound,final⟩ := land (v := 0) (tf := parkedWord r (k+n) d) o e.toWriterStart
    e.window a load e.mode (by
      intro j hj
      by_cases h : j = 14
      · rw [ite_eq_left h,ite_eq_left h]; rfl
      · rw [ite_eq_right h,ite_eq_right h]; exact a.readerImage j hj)
    e.cs e.ss e.rip
  refine ⟨t,out,final cl,drop,by omega,?_, ((out.window.frames.valid d).1 out.window.live).1,
    e.readFd,e.readNr,e.count⟩
  have loop (u : Nat) (lo : k+n ≤ u) (hi : u ≤ k+t) : used r u d = 0 := by
    induction lo with
    | refl => exact e.empty
    | @step j le ih => exact (stationary out.ring le hi d).used.trans (ih (by omega))
  exact loop _ (Nat.add_le_add_left out.idle.order k) (Nat.le_refl _)

theorem scheduledCloseEpipe (o : Ordinary r) (hw : Hardware r) (e : EpipeEntry r k n d old) :
    ∃ t, EpipeResult r k n t d := by
  obtain ⟨a,branch,tail,off⟩ := writeBroken o e
  obtain ⟨l,load⟩ := a.launch o hw e.toWriterStart (nxt := actor d true) e.roots.prev (writerPlan e a)
  obtain ⟨t,out,bound,_⟩ := land (v := broken) (tf := writerWord r (k+n)) o e.toWriterStart
    e.window a load e.mode (by
      intro j hj
      simp only [Option.getD_none,ite_self]
      rw [a.image j hj]
      unfold writerWord
      rw [List.getElem?_eq_getElem (show j < (entryTf r (k+n)).length by simp [entryTf]; exact hj)]
      rfl)
    rfl rfl e.rip
  refine ⟨t,out,by omega,branch,tail,off,e.reqFd,e.reqNr,?_⟩
  refine Eq.trans ?_ e.noReaders
  unfold pipeReaders
  apply loadEq
  intro j hj
  have := pipeAddr_bounds (bootPipe d)
  have := pipe4_toNat (bootPipe d)
  have := Pipes.small_add (a := pipeAddr (bootPipe d) + 4) (i := j) (by omega)
  exact ringEq out.ring (Nat.add_le_add_left out.idle.order k) _ (by omega) (by omega)
    (fun h => by cases h)

theorem EpipeResult.regsKept (h : EpipeResult r k n t d) (u : BitVec 5)
    (hu : u.toNat < 16) (h0 : u ≠ 0) (h1 : u ≠ 1) (h11 : u ≠ 11) :
    R r (k+t) u = R r (k+n) u := by
  refine (h.regs u hu h0 h1 h11).trans ?_
  rcases regCases u hu h0 h1 h11 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

variable {nxt : Slot} {tf : Nat → Word} {log : Tape}

theorem CloseReturn.single (h : CloseReturn r k n t d b nxt rv tf) (lo : n ≤ j) (hi : j < t) :
    Single r k n j t .idle :=
  ⟨h.idle.stop lo hi, hi, h.idle.frames, fun i l u => h.idle.idle i (by omega) u,
    fun i l u => h.idle.quiet i (by omega) u⟩

theorem CloseReturn.histories (h : CloseReturn r k n t d b nxt rv tf) (e : Harness.Pipe) :
    Pipes.sent r k t e = Pipes.sent r k n e ∧ Pipes.taken r k t e = Pipes.taken r k n e := by
  unfold Pipes.sent Pipes.taken
  rw [h.idle.same]
  exact ⟨rfl,rfl⟩

theorem EofResult.single (h : EofResult r k n t d) : Single r k n (n+232) t .idle :=
  h.toCloseReturn.single (by omega) h.dropped

theorem CompiledSeries.ofEof (prior : CompiledSeries r k log n) (done : EofResult r k n t d)
    (tape : WaitTape log n t) : CompiledSeries r k log t :=
  prior.single (fun _ => done.single)
    ⟨fun j lo hi _ => tape j lo hi,tape _ (by omega) done.dropped⟩

theorem CompiledSeries.ofEpipe (prior : CompiledSeries r k log n) (done : EpipeResult r k n t d)
    (tape : WaitTape log n t) : CompiledSeries r k log t :=
  prior.wait (fun _ => done.idle) tape

end JobChannel.HTTPS.Agent
