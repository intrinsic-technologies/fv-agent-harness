import Harness.Proofs.PollScan
import Harness.Proofs.IoStackCopy
import Harness.Proofs.PipeFault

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

variable {a : Word} {v : BitVec 32} {mem mem' : Ram} {start : Nat}
variable {sample : Nat → Word} {deadline tmo : Word}

theorem sysPoll_efault (o : Ordinary r) (a : Entering r k root 0x208680 ret 6)
    (di : reg (stage r k) 7 = Roles.procAddr who) (si : reg (stage r k) 6 = buf)
    (cnt : reg (stage r k) 2 = num n) (pos : 0 < n) (cap : n ≤ 32)
    (room : Space (r.state k).cpu.external (pollSp r k) 12)
    (bad : Transfer.InvalidUserSpan (r.state k).cpu.external who buf (n*8) false) :
    ∃ l, SyscallResult r k l root ret (reg (stage r k) 4) 0xfffffffffffffff2 (StackPart (reg (stage r k) 4)) := by
  have f := sysPoll_to_copy o a di si cnt cap room
  have hi := a.stack.words.first.hi
  obtain ⟨back,err,fl⟩ := Transfer.copyFromUserFault o f.arg (by decide) f.space
    (by omega) (by unfold Harness.chunkMax; omega) (ioBad bad (by omega) f.flow (by omega))
  obtain ⟨done,ax,regs,st⟩ := pollCopyCheck o back.dest
  rw [err,ite_eq_right (by decide)] at done
  have p := back.ptr
  rw [BitVec.sub_add_cancel] at p
  obtain ⟨l0,l1⟩ := pollLe a
  have mid := (ioWiden fl (sub8_le room.fst l0)).trans (.plain st)
  exact ⟨_,sysPoll_return o done ((regs 4 (by decide)).trans p) (ioWords f.image mid) a.low ax
    (f.flow.trans (ioWiden mid l1))⟩

variable {fdBits : BitVec 32}
open Startup Startup.Window
variable {live : Present}

structure PollInput (r : KernelRun) (k l : Nat) (root ret buf : Word) (who : Fin 16) (n : Nat) : Prop where
  dest : Reached r l root 0x2086de
  ptr : reg (stage r l) 4 = pollSp r k
  image : Words (r.state l).cpu.external (reg (stage r k) 4 - 48) (readStack r k ret).tail
  proc : reg (stage r l) 14 = Roles.procAddr who
  count : reg (stage r l) 13 = num n
  bytes : reg (stage r l) 15 = num (n*8)
  bp : reg (stage r l) 5 = reg (stage r k) 4 - 8
  timeout : reg (stage r l) 12 = reg (stage r k) 1
  ufds : reg (stage r l) 3 = buf
  input : StackCopy.InputArray r k l (pollSp r k) buf who (n*8)
  flow : Flow r k l (StackPart (reg (stage r k) 4))

theorem sysPoll_input (o : Ordinary r) (a : Entering r k root 0x208680 ret 6)
    (di : reg (stage r k) 7 = Roles.procAddr who) (si : reg (stage r k) 6 = buf)
    (cnt : reg (stage r k) 2 = num n) (pos : 0 < n) (cap : n ≤ 32)
    (room : Space (r.state k).cpu.external (pollSp r k) 12)
    (ctx : Transfer.CopyContext r k root who live buf (n*8))
    (area : StackCopy.LocalBuffer (r.state k).cpu.external (pollSp r k) (n*8)) :
    ∃ l, PollInput r k l root ret buf who n := by
  have f := sysPoll_to_copy o a di si cnt cap room
  have hi := a.stack.words.first.hi
  have endAt : (pollSp r k).toNat + n*8 ≤ (reg (stage r k) 4 - 48).toNat := by
    have lo := a.stack.words.first.lo
    unfold pollSp
    simp only [BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl,
      show (296 : Word).toNat = 296 from rfl]
    omega
  obtain ⟨back,input,fl⟩ := StackCopy.copyArray o f.arg (by decide) f.space ctx (by omega)
    (by unfold Harness.chunkMax; omega) area f.flow (by omega) endAt
  let j := k+20+Transfer.copyCost buf (n*8)
  obtain ⟨done,_,regs,st⟩ := pollCopyCheck o back.dest
  rw [back.answer,ite_eq_left rfl] at done
  have mid := fl.trans (.plain st)
  have keep (i : BitVec 5) (c : callee i) (ne : i ≠ 4) :
      reg (stage r (j+4)) i = reg (stage r (k+20)) i :=
    (regs i c).trans (back.saved i c ne)
  refine ⟨j+4,done,?_,ioWords f.image mid,?_,?_,?_,?_,?_,?_,
    input.keep (P := fun _ => False) (.plain st) (fun _ _ => id),f.flow.trans (ioWiden mid (pollLe a).2)⟩
  · rw [regs 4 (by decide),back.ptr,f.arg.ptr,BitVec.sub_add_cancel]
  · rw [keep 14 (by decide) (by decide),f.proc]
  · rw [keep 13 (by decide) (by decide),f.count]
  · rw [keep 15 (by decide) (by decide),f.bytes]
  · rw [keep 5 (by decide) (by decide),f.bp]
  · rw [keep 12 (by decide) (by decide),f.timeout]
  · rw [keep 3 (by decide) (by decide),f.ufds]

def PollAccess (r : KernelRun) (k : Nat) (root : Word) (who : Fin 16) (buf : Word) (n : Nat) :=
  n = 0 ∨ ∃ live, Transfer.CopyContext r k root who live buf (n*8)

def PollCopyMask (sp : Word) (who : Fin 16) (buf : Word) (n : Nat) (x : Word) :=
  StackPart sp x ∨ StackCopy.Seen (Transfer.userByte who buf) (n*8) x

private theorem pollMoveWords {initial : Ram} {answers : Nat → BitVec 32} (out : PollOutputWith (r.state k).cpu.external sp initial who buf n answers)
    (fl : Flow r k l (StackPart sp)) (b : StackCopy.LocalBuffer (r.state k).cpu.external sp (n*8)) :
    PollOutputWith (r.state l).cpu.external sp initial who buf n answers := by
  apply out.copy
  intro i hi
  have eq : (sp+num i).toNat = sp.toNat+i := b.addr hi
  have := b.hi
  exact fl.frame _ (.inl (by omega)) (fun hit => by have := hit.2; omega)

private theorem PollAccess.high {x : Word} (access : PollAccess r k root who buf n)
    (hit : StackCopy.Seen (Transfer.userByte who buf) (n*8) x) : 2^32 ≤ x.toNat := by
  obtain ⟨i,lt,rfl⟩ := hit
  rcases access with zero | ⟨_,ctx⟩
  · omega
  · exact (Transfer.userByte_bounds who ctx.span lt).1

private theorem PollAccess.move (access : PollAccess r k root who buf n) (fl : Flow r k l P)
    (bounds : ∀ x, P x → 0x20d210 ≤ x.toNat ∧ x.toNat < 0x1600000) :
    PollAccess r l root who buf n := by
  rcases access with zero | ⟨_,ctx⟩
  · exact .inl zero
  · exact .inr ⟨_,StackCopy.preserveContext ctx fl bounds⟩

theorem sysPoll_copyOut_with {initial : Ram} {answers : Nat → BitVec 32} (o : Ordinary r) (h : Reached r k root 0x20888f)
    (ptr : reg (stage r k) 4 = sp) (bp : reg (stage r k) 5 = sp+336)
    (proc : reg (stage r k) 14 = Roles.procAddr who)
    (saved : PollSaved (r.state k).cpu.external sp buf tmo n)
    (out : PollOutputWith (r.state k).cpu.external sp initial who buf n answers)
    (room : Space (r.state k).cpu.external sp 12) (cap : n ≤ 32)
    (area : StackCopy.LocalBuffer (r.state k).cpu.external sp (n*8))
    (access : PollAccess r k root who buf n) :
    ∃ l, Reached r l root 0x2088b4 ∧ reg (stage r l) 4 = sp ∧ reg (stage r l) 0 = reg (stage r k) 15 ∧
      Flow r k l (PollCopyMask sp who buf n) ∧
      PollOutputWith (r.state l).cpu.external (Transfer.userAt (Transfer.homeOf who) buf) initial who buf n answers := by
  obtain ⟨call,pre,ready⟩ := pollSend o h ptr bp proc saved room.fst
  have space := flowSpace pre room.rest
  have hi := area.hi
  have acc := access.move pre (fun _ st => by unfold StackPart at st; omega)
  have before := pollMoveWords out pre area
  have below := sub8Bound room.fst
  by_cases zero : n = 0
  · subst n
    obtain ⟨back,ax,fl⟩ := Transfer.copyToZero o call (by decide) space
    obtain ⟨dest,pos,answer,end0⟩ := pollCopyDone o back.dest (by rw [back.ptr,BitVec.sub_add_cancel]) ax
    rw [back.keep 15 (by decide) (by decide),ready] at answer
    have all := (pre.trans (ioWiden fl (by omega : (sp-8).toNat ≤ sp.toNat))).trans end0
    exact ⟨_,dest,pos,answer,all.allow (fun _ => Or.inl),⟨fun _ lt => by omega,fun _ lt => by omega⟩⟩
  obtain ⟨live,ctx⟩ := acc.resolve_left zero
  obtain ⟨back,mv⟩ := StackCopy.copyToUser o call (by decide) space ctx (by omega)
    (by unfold Harness.chunkMax; omega) (area.move pre) below
  have result := before.copy (Transfer.userAt (Transfer.homeOf who) buf) _ mv.copied
  obtain ⟨dest,pos,answer,end0⟩ := pollCopyDone o back.dest
    (by rw [back.ptr,call.ptr,BitVec.sub_add_cancel]) back.answer
  rw [back.saved 15 (by decide) (by decide),ready] at answer
  have tail : Flow r (k+5) _ (PollCopyMask sp who buf n) :=
    mv.flow.allow (fun x hit => hit.imp_left (fun st => ⟨st.1,by have := st.2; omega⟩))
  refine ⟨_,dest,pos,answer,((pre.allow (fun _ => Or.inl)).trans tail).trans (end0.allow (fun _ => Or.inl)),?_⟩
  apply result.copy
  intro i lt
  have high := (Transfer.userByte_bounds who ctx.span lt).1
  exact end0.frame _ (.inr (.inr high)) (fun st => by
    have hh : (Transfer.userByte who buf i).toNat < sp.toNat := st.2; omega)

theorem sysPoll_input_zero (o : Ordinary r) (a : Entering r k root 0x208680 ret 6)
    (di : reg (stage r k) 7 = Roles.procAddr who) (si : reg (stage r k) 6 = buf)
    (cnt : reg (stage r k) 2 = num n) (zero : n = 0) (cap : n ≤ 32)
    (room : Space (r.state k).cpu.external (pollSp r k) 12)
    (area : StackCopy.LocalBuffer (r.state k).cpu.external (pollSp r k) (n*8)) :
    ∃ l, PollInput r k l root ret buf who n := by
  subst n
  have f := sysPoll_to_copy o a di si cnt cap room
  obtain ⟨back,ans,write⟩ := Transfer.copyFromZero o f.arg (by decide) f.space
  let j := k+20+32
  have input : StackCopy.InputArray r k j (pollSp r k) buf who (0*8) :=
    ⟨(area.move f.flow).move write,fun _ bad => by omega⟩
  have fl := ioWiden write (sub8_le room.fst (pollLe a).1)
  obtain ⟨done,_,regs,st⟩ := pollCopyCheck o back.dest
  rw [ans,ite_eq_left rfl] at done
  have mid := fl.trans (.plain st)
  have keep (i : BitVec 5) (c : callee i) (ne : i ≠ 4) :
      reg (stage r (j+4)) i = reg (stage r (k+20)) i :=
    (regs i c).trans (back.keep i c ne)
  refine ⟨j+4,done,?_,ioWords f.image mid,?_,?_,?_,?_,?_,?_,
    input.keep (P := fun _ => False) (.plain st) (fun _ _ => id),f.flow.trans (ioWiden mid (pollLe a).2)⟩
  · rw [regs 4 (by decide),back.ptr,BitVec.sub_add_cancel]
  · rw [keep 14 (by decide) (by decide),f.proc]
  · rw [keep 13 (by decide) (by decide),f.count]
  · rw [keep 15 (by decide) (by decide),f.bytes]
  · rw [keep 5 (by decide) (by decide),f.bp]
  · rw [keep 12 (by decide) (by decide),f.timeout]
  · rw [keep 3 (by decide) (by decide),f.ufds]

structure PollStageWith (r : KernelRun) (k start l : Nat) (root ret buf : Word) (who : Fin 16)
    (n : Nat) (sample : Nat → Word) (answers : Nat → BitVec 32) : Prop where
  dest : Reached r l root 0x20886a
  ptr : reg (stage r l) 4 = pollSp r k
  bp : reg (stage r l) 5 = pollSp r k + 336
  proc : reg (stage r l) 14 = Roles.procAddr who
  ready : reg (stage r l) 15 = num (pollCount answers n)
  out : PollOutputWith (r.state l).cpu.external (pollSp r k) (r.state k).cpu.external who buf n answers
  saved : PollSaved (r.state l).cpu.external (pollSp r k) buf (reg (stage r k) 1) n
  image : Words (r.state l).cpu.external (reg (stage r k) 4 - 48) (readStack r k ret).tail
  limit : memLoad (r.state l).cpu.external (pollDeadlineAddr who) 64 = pollLimit r k who sample start
  flow : Flow r k l (PollWrites (reg (stage r k) 4) who)

abbrev PollStage (r : KernelRun) (k start l : Nat) (root ret buf : Word) (who : Fin 16)
    (n : Nat) (sample : Nat → Word) :=
  PollStageWith r k start l root ret buf who n sample (pollUser (r.state k).cpu.external who buf)

private theorem pollBounds (a : Entering r k root 0x208680 ret 6) :
    (pollSp r k).toNat + 296 ≤ (reg (stage r k) 4 - 48).toNat ∧
    (reg (stage r k) 4 - 48).toNat ≤ (reg (stage r k) 4).toNat ∧
    (reg (stage r k) 4).toNat ≤ 0x1600000 := by
  have lo := a.stack.words.first.lo
  have hi := a.stack.words.first.hi
  unfold pollSp
  simp only [BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl,show (296 : Word).toNat = 296 from rfl]
  omega

private theorem pollLocalBound {x : Word} (base : 0x1200000 ≤ sp.toNat)
    (hit : PollLocals sp x) : 0x1200000 ≤ x.toNat ∧ x.toNat < sp.toNat + 296 := by
  rcases hit with st | rg
  · exact ⟨st.1,by have := st.2; omega⟩
  · omega

private theorem pollStackBound {x : Word} (base : 0x1200000 ≤ sp.toNat)
    (hit : PollStack sp n x) : 0x1200000 ≤ x.toNat ∧ x.toNat < sp.toNat+n*8 := by
  rcases hit with st | rg
  · exact ⟨st.1,by have := st.2; omega⟩
  · unfold RangeMask at rg; omega

private theorem pollWritesBound {x : Word} (hi : sp.toNat ≤ 0x1600000)
    (hit : PollWrites sp who x) : 0x20d210 ≤ x.toNat ∧ x.toNat < 0x1600000 := by
  have bd := pollDeadlineBound who
  rcases hit with st | rg
  · unfold StackPart at st; omega
  · unfold RangeMask at rg; omega

private theorem pollDeadlineKeep (fl : Flow r k l P)
    (off : ∀ x, P x → 0x1200000 ≤ x.toNat ∨ 2^32 ≤ x.toNat) (who : Fin 16) :
    memLoad (r.state l).cpu.external (pollDeadlineAddr who) 64 =
    memLoad (r.state k).cpu.external (pollDeadlineAddr who) 64 := by
  have bd := pollDeadlineBound who
  apply flowMemLoadEq fl _ _ (by omega)
  intro i lt hit
  have x := small_add (a := pollDeadlineAddr who) (i := i) (by omega)
  have := off _ hit; omega

theorem sysPoll_stage_with {Goal : Nat → (Nat → BitVec 32) → Prop} (o : Ordinary r) (a : Entering r k root 0x208680 ret 6)
    (clock : ClockReady r k) (inp : PollInput r k start root ret buf who n)
    (room : Space (r.state k).cpu.external (pollSp r k) 12)
    (area : StackCopy.LocalBuffer (r.state k).cpu.external (pollSp r k) 296) (cap : n ≤ 32)
    (live : LiveTables (r.state k).cpu.external) (links : PollLinks (r.state k).cpu.external)
    (scanLoop : ∀ {m} u, PollInitial r m u root (pollSp r k) buf (reg (stage r k) 1) who n →
      (0 < n → Contains (r.state u).cpu.external (pollSp r k+264) (num n)) →
      StackCopy.InputArray r k u (pollSp r k) buf who (n*8) →
      PollTables (r.state k).cpu.external (r.state u).cpu.external →
      LiveTables (r.state u).cpu.external → PollLinks (r.state k).cpu.external →
      Space (r.state u).cpu.external (pollSp r k) 12 →
      k ≤ u → ∃ l answers, PollScannedWith r k u l root (pollSp r k) buf who n answers ∧ Goal l answers) :
    ∃ l answers, PollStageWith r k start l root ret buf who n (clockSample r) answers ∧ Goal l answers := by
  let base := pollSp r k
  have bottom := area.lo
  have bd := pollDeadlineBound who
  obtain ⟨stackEnd,le,hi⟩ := pollBounds a
  obtain ⟨m,loc,limit,first,keep⟩ := sysPoll_deadline o inp.dest inp.proc (live.flow inp.flow) (clock.stack inp.flow)
    (by rw [inp.ptr]; exact (flowSpace inp.flow room).limit (by decide))
  rw [inp.ptr] at first
  have old : memLoad (r.state start).cpu.external (Roles.procAddr who+0x2b0) 32 =
      memLoad (r.state k).cpu.external (Roles.procAddr who+0x2b0) 32 := by
    have bound : (Roles.procAddr who+0x2b0).toNat+4 ≤ 0x1200000 :=
      (by decide : ∀ s : Fin 16, (Roles.procAddr s+0x2b0).toNat+4 ≤ 0x1200000) who
    exact pollLow inp.flow bound
  unfold pollDeadline at limit
  rw [old,pollDeadlineKeep inp.flow (fun _ st => Or.inl st.1),lo,inp.timeout] at limit
  have bp : reg (stage r m) 5 = base + 336 := by
    rw [keep 5 (by decide),inp.bp]
    unfold base pollSp
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  have fm := inp.flow.join first
  obtain ⟨u,init,spill⟩ := sysPoll_setup_full o loc ((keep 4 (by decide)).trans inp.ptr) bp
    ((keep 14 (by decide)).trans inp.proc) ((keep 12 (by decide)).trans inp.timeout)
    ((keep 3 (by decide)).trans inp.ufds) ((keep 13 (by decide)).trans inp.count)
    ((keep 15 (by decide)).trans inp.bytes) cap (area.move fm)
  have front := first.join init.flow
  have orig : Flow r k u (PollWrites (reg (stage r k) 4) who) := by
    refine (inp.flow.allow (fun _ => Or.inl)).trans (front.allow ?_)
    intro x hit
    rcases hit with (st | rg) | localHit
    · exact .inl ⟨st.1,by have := st.2; omega⟩
    · exact .inr rg
    · have := pollLocalBound bottom localHit; exact .inl ⟨this.1,by omega⟩
  have copied := inp.input.keep front (fun i lt hit => by
    have addr := inp.input.area.addr lt
    rcases hit with (st | rg) | (st | rg)
    · have := st.2; omega
    · unfold RangeMask at rg; omega
    · have := st.2; omega
    · have h : (pollSp r k).toNat+264 ≤ (StackCopy.localByte base i).toNat := rg.1
      unfold base at h; omega)
  obtain ⟨l,answers,scan,cert⟩ := scanLoop u init spill copied (PollTables.writes orig) (live.flow orig)
    links (flowSpace orig room) orig.order
  have saved := pollSavedKeep init.saved (area.move orig) scan.flow (fun x ge _ hit => by
    have := pollStackBound bottom hit; omega)
  have tail := init.flow.join scan.flow
  have endAt := front.join scan.flow
  have image := inp.image.above (mem' := (r.state l).cpu.external) (fun x ge hi' =>
    endAt.frame _ (.inl hi') (fun hit => by
      rcases hit with ((st | rg) | localHit) | stackHit
      · have := st.2; omega
      · unfold RangeMask at rg; omega
      · have := pollLocalBound bottom localHit; omega
      · have := pollStackBound bottom stackHit; omega))
  have off (x : Word) (hit : PollLocals base x ∨ PollStack base n x) : 0x1200000 ≤ x.toNat ∨ 2^32 ≤ x.toNat :=
    .inl (hit.elim (fun t => (pollLocalBound bottom t).1) (fun t => (pollStackBound bottom t).1))
  have final := (pollDeadlineKeep tail off who).trans limit
  refine ⟨l,answers,⟨scan.dest,scan.ptr,scan.bp,scan.proc,scan.ready,scan.out,saved,image,final,orig.trans (scan.flow.allow ?_)⟩,cert⟩
  intro x hit
  have := pollStackBound bottom hit
  exact .inl ⟨this.1,by omega⟩

theorem sysPoll_stage (o : Ordinary r) (a : Entering r k root 0x208680 ret 6)
    (clock : ClockReady r k) (inp : PollInput r k start root ret buf who n)
    (room : Space (r.state k).cpu.external (pollSp r k) 12)
    (area : StackCopy.LocalBuffer (r.state k).cpu.external (pollSp r k) 296) (cap : n ≤ 32)
    (live : LiveTables (r.state k).cpu.external) (links : PollLinks (r.state k).cpu.external)
    (deny : PollAllowed (r.state k).cpu.external who (Transfer.userAt (Transfer.homeOf who) buf) n) :
    ∃ l, PollStage r k start l root ret buf who n (clockSample r) := by
  let answers := pollUser (r.state k).cpu.external who buf
  obtain ⟨l,values,stage,eq⟩ := sysPoll_stage_with (Goal := fun _ x => x = answers) o a clock inp room area
    cap live links (by
      intro m u init _ copied same tables refs _ _
      obtain ⟨l,out⟩ := sysPoll_scan o init cap copied same tables refs deny
      exact ⟨l,answers,out,rfl⟩)
  subst values
  exact ⟨l,stage⟩

def PollEffect (sp : Word) (who : Fin 16) (buf : Word) (n : Nat) (block : Prop) (x : Word) : Prop :=
  PollWrites sp who x ∨ (¬ block ∧ StackCopy.Seen (Transfer.userByte who buf) (n*8) x)

def pollBlocked (r : KernelRun) (k start j : Nat) (who : Fin 16) (buf : Word) (n : Nat) (sample : Nat → Word) :=
  pollWait (reg (stage r k) 1) (pollReady r k who buf n) (pollLimit r k who sample start) (sample (j+1))

instance (r : KernelRun) (k start j : Nat) (who : Fin 16) (buf : Word) (n : Nat) (sample : Nat → Word) :
    Decidable (pollBlocked r k start j who buf n sample) := by unfold pollBlocked; infer_instance

def pollBlockedWith (r : KernelRun) (k start j : Nat) (who : Fin 16) (answers : Nat → BitVec 32)
    (n : Nat) (sample : Nat → Word) :=
  pollWait (reg (stage r k) 1) (num (pollCount answers n)) (pollLimit r k who sample start) (sample (j+1))

instance (r : KernelRun) (k start j : Nat) (who : Fin 16) (answers : Nat → BitVec 32)
    (n : Nat) (sample : Nat → Word) :
    Decidable (pollBlockedWith r k start j who answers n sample) := by unfold pollBlockedWith; infer_instance

structure PollResultWith (r : KernelRun) (k l : Nat) (root ret buf : Word) (who : Fin 16) (n : Nat)
    (sample : Nat → Word) (start j : Nat) (answers : Nat → BitVec 32) : Prop where
  returned : SyscallResult r k l root ret (reg (stage r k) 4)
    (if pollBlockedWith r k start j who answers n sample then parked else num (pollCount answers n))
    (PollEffect (reg (stage r k) 4) who buf n (pollBlockedWith r k start j who answers n sample))
  clocks : ∃ cut, PollInput r k start root ret buf who n ∧ PollStageWith r k start cut root ret buf who n sample answers ∧
    (j = cut+2 ∨ j = cut+4) ∧
    (lo (stage r k) 1 ≠ 0 → num (pollCount answers n) = 0 → Reached r (j+1) root 0x206d60)
  limit : memLoad (r.state l).cpu.external (pollDeadlineAddr who) 64 = pollLimit r k who sample start
  copy : ¬ pollBlockedWith r k start j who answers n sample →
    PollOutputWith (r.state l).cpu.external (Transfer.userAt (Transfer.homeOf who) buf) (r.state k).cpu.external who buf n answers
  tables : PollTables (r.state k).cpu.external (r.state l).cpu.external
  quiet : ∀ t, k ≤ t → t < l → NoIssue r t

abbrev PollResult (r : KernelRun) (k l : Nat) (root ret buf : Word) (who : Fin 16) (n : Nat)
    (sample : Nat → Word) (start j : Nat) :=
  PollResultWith r k l root ret buf who n sample start j (pollUser (r.state k).cpu.external who buf)

private theorem pollUnwind {v : Word} (o : Ordinary r) (h : Reached r k root 0x2088b4)
    (s : reg (stage r k) 4 = pollSp r entry)
    (saved : Words (r.state k).cpu.external (reg (stage r entry) 4 - 48) (readStack r entry ret).tail)
    (low : ret.toNat < 2^32) (ax : reg (stage r k) 0 = v) :
    Unwound r entry k (k+8) root ret v := by
  have a : Changed r k root 0x2088bb 4 (reg (stage r k) 4 + 296) := ioAdd32 o h 296 b2088b4
  have pos : reg (stage r (k+1)) 4 = reg (stage r entry) 4 - 48 := by
    rw [a.val,s,pollSp,BitVec.sub_add_cancel]
  have done := ioRestore o a.dest pos (saved.above (.plain a.below)) low
    b2088bb b2088bc b2088be b2088c0 b2088c2 b2088c4 b2088c5
  rw [a.other 0 (by decide),ax] at done
  exact ⟨a.still.trans done.steps,done.dest,done.ptr,done.answer,done.saved⟩

theorem PollAccess.preserved {block : Prop} (access : PollAccess r k root who buf n)
    (fl : Flow r k l (PollEffect sp who buf n block)) :
    PollTables (r.state k).cpu.external (r.state l).cpu.external := by
  intro x _ hi off
  refine fl.frame _ (.inl (by omega)) ?_
  rintro ((st | rg) | ⟨_,user⟩)
  · have := st.1; omega
  · exact off who rg
  · have := access.high user; omega

theorem sysPoll_finish_with {answers : Nat → BitVec 32} (o : Ordinary r) (a : Entering r k root 0x208680 ret 6)
    (clock : ClockReady r k) (inp : PollInput r k start root ret buf who n)
    (st : PollStageWith r k start l root ret buf who n (clockSample r) answers)
    (room : Space (r.state k).cpu.external (pollSp r k) 12)
    (area : StackCopy.LocalBuffer (r.state k).cpu.external (pollSp r k) 296) (cap : n ≤ 32)
    (live : LiveTables (r.state k).cpu.external) (access : PollAccess r k root who buf n) :
    ∃ j u, l ≤ u ∧ PollResultWith r k u root ret buf who n (clockSample r) start j answers := by
  obtain ⟨bottom,le,hi⟩ := pollBounds a
  have atGate := clock.move st.flow (by
    intro x hit
    rcases hit with stack | deadlineHit
    · exact Nat.le_trans (by decide : 0x20d210 ≤ 0x1200000) stack.1
    · exact Nat.le_trans (pollDeadlineBound who).1 deadlineHit.1)
  obtain ⟨j,m,branch⟩ := sysPoll_decide o st.dest atGate st.ptr st.bp st.proc st.saved.time st.limit
    (live.flow st.flow) ((flowSpace st.flow room).limit (by decide))
  rw [st.ready] at branch
  let block := pollBlockedWith r k start j who answers n (clockSample r)
  let mask := PollEffect (reg (stage r k) 4) who buf n block
  have pre : Flow r k m (PollWrites (reg (stage r k) 4) who) := st.flow.trans (branch.flow.allow
    (fun _ hit => Or.inl ⟨hit.1,by have := hit.2; omega⟩))
  have access' := access.move pre (fun _ => pollWritesBound hi)
  have ready : reg (stage r m) 15 = num (pollCount answers n) := (branch.keep 15 (by decide)).trans st.ready
  have pos : reg (stage r m) 4 = pollSp r k := (branch.keep 4 (by decide)).trans st.ptr
  have pc := branch.dest
  have done : ∃ u, Reached r u root 0x2088b4 ∧ reg (stage r u) 4 = pollSp r k ∧
      reg (stage r u) 0 = (if block then parked else num (pollCount answers n)) ∧
      Flow r m u (PollCopyMask (pollSp r k) who buf n) ∧ Flow r k u mask ∧
      (¬ block → PollOutputWith (r.state u).cpu.external (Transfer.userAt (Transfer.homeOf who) buf)
        (r.state k).cpu.external who buf n answers) := by
    by_cases wait : block
    · rw [ite_eq_left wait]
      change Reached r m root (if block then _ else _) at pc
      rw [ite_eq_left wait] at pc
      exact ⟨m,pc,pos,branch.block wait,.refl,pre.allow (fun _ => Or.inl),fun bad => False.elim (bad wait)⟩
    rw [ite_eq_right wait]
    change Reached r m root (if block then _ else _) at pc
    rw [ite_eq_right wait] at pc
    have bufArea := area.part 0 (n*8) (by omega) (a := pollSp r k) (BitVec.add_zero _)
    have saved := pollSavedKeep st.saved (area.move st.flow) branch.flow
      (fun x ge _ hit => by have := hit.2; omega)
    have out := pollMoveWords st.out branch.flow (bufArea.move st.flow)
    obtain ⟨u,loc,rsp,ans,tail,final⟩ := sysPoll_copyOut_with o pc pos ((branch.keep 5 (by decide)).trans st.bp)
      ((branch.keep 14 (by decide)).trans st.proc) saved out (flowSpace pre room) cap (bufArea.move pre) access'
    refine ⟨u,loc,rsp,ans.trans ready,tail,(pre.allow (Q := mask) (fun _ => Or.inl)).trans (tail.allow ?_),
      fun _ => final⟩
    intro x hit
    rcases hit with st | user
    · exact .inl (.inl ⟨st.1,by have := st.2; omega⟩)
    · exact .inr ⟨wait,user⟩
  obtain ⟨u,loc,rsp,ans,tail,flow,output⟩ := done
  have after : Flow r l u (PollCopyMask (pollSp r k) who buf n) :=
    (branch.flow.allow (fun _ => Or.inl)).trans tail
  have image := st.image.above (mem' := (r.state u).cpu.external) (fun x ge lt =>
    after.frame _ (.inl lt) (fun hit => by
      rcases hit with small | high
      · have := small.2; omega
      · have := access.high high; omega))
  have ret' := pollUnwind o loc rsp image a.low ans
  have res : SyscallResult r k (u+8) root ret (reg (stage r k) 4)
      (if block then parked else num (pollCount answers n)) mask := ioRebase ret' flow
  have off (x : Word) (hit : PollCopyMask (pollSp r k) who buf n x) : 0x1200000 ≤ x.toNat ∨ 2^32 ≤ x.toNat :=
    hit.imp (fun st => st.1) (fun user => access.high user)
  have deadline' := (pollDeadlineKeep (after.trans (.plain ret'.steps)) off who).trans st.limit
  refine ⟨j,u+8,Nat.le_trans after.order (Nat.le_add_right _ _),res,⟨l,inp,st,branch.gate,branch.clock⟩,deadline',?_,access.preserved res.flow,res.flow.quiet⟩
  intro returned
  apply (output returned).copy
  intro i lt
  exact ret'.steps.high.ram _ (.inr (access.high ⟨i,lt,rfl⟩))

theorem sysPoll_finish (o : Ordinary r) (a : Entering r k root 0x208680 ret 6)
    (clock : ClockReady r k) (inp : PollInput r k start root ret buf who n)
    (st : PollStage r k start l root ret buf who n (clockSample r))
    (room : Space (r.state k).cpu.external (pollSp r k) 12)
    (area : StackCopy.LocalBuffer (r.state k).cpu.external (pollSp r k) 296) (cap : n ≤ 32)
    (live : LiveTables (r.state k).cpu.external) (access : PollAccess r k root who buf n) :
    ∃ j u, PollResult r k u root ret buf who n (clockSample r) start j := by
  obtain ⟨j,u,_,out⟩ := sysPoll_finish_with o a clock inp st room area cap live access
  exact ⟨j,u,out⟩

theorem sysPoll (o : Ordinary r) (a : Entering r k root 0x208680 ret 6)
    (di : reg (stage r k) 7 = Roles.procAddr who) (si : reg (stage r k) 6 = buf)
    (cnt : reg (stage r k) 2 = num n) (cap : n ≤ 32)
    (room : Space (r.state k).cpu.external (pollSp r k) 12)
    (area : StackCopy.LocalBuffer (r.state k).cpu.external (pollSp r k) 296)
    (live : LiveTables (r.state k).cpu.external) (links : PollLinks (r.state k).cpu.external)
    (access : PollAccess r k root who buf n) (clock : ClockReady r k)
    (deny : PollAllowed (r.state k).cpu.external who (Transfer.userAt (Transfer.homeOf who) buf) n) :
    ∃ start j u, PollResult r k u root ret buf who n (clockSample r) start j := by
  have localArea := area.part 0 (n*8) (by omega) (a := pollSp r k) (BitVec.add_zero _)
  have input : ∃ start, PollInput r k start root ret buf who n := by
    by_cases zero : n = 0
    · exact sysPoll_input_zero o a di si cnt zero cap room localArea
    obtain ⟨_,ctx⟩ := access.resolve_left zero
    exact sysPoll_input o a di si cnt (Nat.pos_of_ne_zero zero) cap room ctx localArea
  obtain ⟨start,inp⟩ := input
  obtain ⟨l,st⟩ := sysPoll_stage o a clock inp room area cap live links deny
  exact ⟨start,sysPoll_finish o a clock inp st room area cap live access⟩

theorem PollTables.fds (same : PollTables mem mem') (s : Fin 16) (fd : Fin 32) :
    fdOfile mem' s fd = fdOfile mem s fd ∧ fdFlags mem' s fd = fdFlags mem s fd := by
  have addr := fdAddr_val s fd
  have flag := fdFlagsAddr_val s fd
  have base := Dispatch.procAddr_val s
  have cap := fd.isLt
  unfold fdOfile fdFlags
  exact ⟨congrArg BitVec.toNat (same.field s (by omega) (by omega) (by omega)),
    same.field s (by omega) (by omega) (by omega)⟩

theorem PollTables.confined (same : PollTables mem mem') (conf : ConfinedFds mem) : ConfinedFds mem' := by
  intro s fd d wr ref
  rw [(same.fds s fd).1] at ref
  rw [(same.fds s fd).2]
  exact conf s fd d wr ref

variable {j : Nat}

theorem PollResultWith.preserves {answers : Nat → BitVec 32}
    (h : PollResultWith r k l root ret buf who n sample start j answers)
    (access : PollAccess r k root who buf n) (t : Nat) (le : k ≤ t) (lt : t < l) :
    NoIssue r t ∧ PollTables (r.state t).cpu.external (r.state (t+1)).cpu.external ∧
    ∀ x : Word, x.toNat < 0x1200000 → ¬ RangeMask (pollDeadlineAddr who) 8 x →
      (r.state (t+1)).cpu.external[x]? = (r.state t).cpu.external[x]? := by
  have keep (x : Word) (lo : x.toNat < 0x1200000) (off : ¬ RangeMask (pollDeadlineAddr who) 8 x) :
      (r.state (t+1)).cpu.external[x]? = (r.state t).cpu.external[x]? := by
    refine h.returned.flow.tick _ le lt x lo ?_
    rintro ((st|deadlineHit)|⟨_,user⟩)
    · have := st.1; omega
    · exact off deadlineHit
    · have := access.high user; omega
  exact ⟨h.quiet _ le lt, fun x _ hi sep => keep x (by omega) (sep who), keep⟩

theorem PollResultWith.blocked {answers : Nat → BitVec 32}
    (h : PollResultWith r k l root ret buf who n sample start j answers)
    (a : Entering r k root 0x208680 ret 6) (wait : pollBlockedWith r k start j who answers n sample) :
    reg (stage r l) 0 = parked ∧ ∀ x : Word, 2^32 ≤ x.toNat →
      (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? := by
  have ans := h.returned.rax
  rw [ite_eq_left wait] at ans
  refine ⟨ans,?_⟩
  intro x high
  refine h.returned.flow.frame x (.inr (.inr high)) ?_
  rintro ((st|hit)|⟨no,_⟩)
  · obtain ⟨_,_,hi⟩ := pollBounds a
    have := st.2; omega
  · have := pollDeadlineBound who
    unfold RangeMask at hit; omega
  · exact no wait

theorem PollResult.preserves (h : PollResult r k l root ret buf who n sample start j)
    (access : PollAccess r k root who buf n) (t : Nat) (le : k ≤ t) (lt : t < l) :
    NoIssue r t ∧ PollTables (r.state t).cpu.external (r.state (t+1)).cpu.external ∧
    ∀ x : Word, x.toNat < 0x1200000 → ¬ RangeMask (pollDeadlineAddr who) 8 x →
      (r.state (t+1)).cpu.external[x]? = (r.state t).cpu.external[x]? :=
  PollResultWith.preserves h access t le lt

theorem PollResult.blocked (h : PollResult r k l root ret buf who n sample start j)
    (a : Entering r k root 0x208680 ret 6) (wait : pollBlocked r k start j who buf n sample) :
    reg (stage r l) 0 = parked ∧ ∀ x : Word, 2^32 ≤ x.toNat →
      (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? :=
  PollResultWith.blocked h a wait

end JobChannel.HTTPS.Agent.Low
