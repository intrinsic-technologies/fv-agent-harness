import Harness.Proofs.PollFrame
import Harness.Proofs.IoClock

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

variable {a : Word} {v : BitVec 32} {mem mem' : Ram}

variable {sample : Nat → Word} {deadline : Word}

private theorem pollClockCall (o : Ordinary r) (h : Reached r k root p)
    (clock : ClockReady r k)
    (room : Space (r.state k).cpu.external (reg (stage r k) 4) 3)
    (loc : p = 0x2086ed ∧ ret = 0x2086f2 ∨ p = 0x208875 ∧ ret = 0x20887a) :
    ∃ l, Reached r l root ret ∧ reg (stage r l) 0 = clockSample r (k+1) ∧
      Flow r k l (StackPart (reg (stage r k) 4)) ∧
      ∀ j, callee j → reg (stage r l) j = reg (stage r k) j := by
  have c : Pushed r k root 0x206d60 (reg (stage r k) 4-8) ret := by
    rcases loc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact call o h rfl room.fst 0xffffe66e b2086ed (by decide)
    · exact call o h rfl room.fst 0xffffe4e6 b208875 (by decide)
  have enter : Entering r (k+1) root 0x206d60 ret 2 :=
    ⟨c.dest,Stack.start (by rw [c.ptr]; exact room.rest.move (fun _ x => c.keep x))
      (by rw [c.ptr]; exact ⟨c.keep room.fst,c.top⟩),by rcases loc with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide⟩
  obtain ⟨back,fl⟩ := clockNowNs o enter (clock.stack (Flow.push c (sub8Bound room.fst)))
  rw [c.ptr] at fl
  refine ⟨k+1+18,back.dest,back.answer,(Flow.push c (sub8Bound room.fst)).trans
    (ioWiden fl (sub8_le room.fst (Nat.le_refl _))),?_⟩
  intro j hj
  by_cases eq : j = 4
  · rw [eq,back.ptr,c.ptr,BitVec.sub_add_cancel]
  · rw [back.saved j hj eq,c.regs j eq]

def pollTimeout (timeout : BitVec 32) (start : Word) : Word :=
  if timeout.msb then 0xffffffffffffffff else
    BitVec.ofInt 64 ((timeout.setWidth 64).toInt * 1000000) + start

def pollDeadline (m : Ram) (who : Fin 16) (timeout : BitVec 32) (start : Word) : Word :=
  if memLoad m (Roles.procAddr who + 0x2b0) 32 = 2 then memLoad m (pollDeadlineAddr who) 64
  else pollTimeout timeout start

def PollWrites (sp : Word) (who : Fin 16) (x : Word) := StackPart sp x ∨ RangeMask (pollDeadlineAddr who) 8 x

private theorem pollTimeSign (o : Ordinary r) (h : Reached r k root 0x2086e8) :
    Retained r k root 0x2086eb ∧ cc (stage r (k+1)) 8 = (lo (stage r k) 12).msb := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2086eb
    (test_r32_r32_rex_effect_step 0x2086e8 0x45 0xe4 (by decide) rfl)
    (test_r32_r32_rex_effect_exact 0x2086e8 0x45 0xe4 (by decide) rfl) h.pc b2086e8 rfl rfl
  have hf := e.flags
  change (testFlags (lo (stage r k) 12 &&& lo (stage r k) 12)).Allows (flags t) at hf
  rw [BitVec.and_self] at hf
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [cc,(Fetched.result step o).next o]
  exact testFlags_sf hf

private theorem pollFresh (o : Ordinary r) (h : Reached r k root 0x2086e8)
    (clock : ClockReady r k) (room : Space (r.state k).cpu.external (reg (stage r k) 4) 3) :
    ∃ l, Reached r l root 0x208708 ∧
      reg (stage r l) 1 = pollTimeout (lo (stage r k) 12) (clockSample r (k+3)) ∧
      Flow r k l (StackPart (reg (stage r k) 4)) ∧
      ∀ j, callee j → reg (stage r l) j = reg (stage r k) j := by
  obtain ⟨a,sg⟩ := pollTimeSign o h
  have b := cond8 o a.dest 8 0x14 _ sg b2086eb (by decide)
  have first : Flow r k (k+2) (StackPart (reg (stage r k) 4)) := .plain (a.still.trans b.still)
  have pc := b.dest
  unfold pollTimeout
  cases neg : (lo (stage r k) 12).msb with
  | true =>
    rw [neg] at pc
    have w : Changed r (k+2) root 0x208708 1 0xffffffffffffffff :=
      mov64Imm32Step o pc 0x48 0xc1 (by decide) rfl rfl 0xffffffff b208701
    refine ⟨_,w.dest,w.val,first.trans (.plain w.still),?_⟩
    intro j hj
    have ne : j ≠ 1 := by intro e; subst j; exact absurd hj (by decide)
    rw [w.other j ne,b.regs,a.regs]
  | false =>
    rw [neg] at pc
    obtain ⟨m,loc,now,fl,keep⟩ := pollClockCall (ret := 0x2086f2) o pc (clock.stack first)
      (by rw [b.regs,a.regs]; exact flowSpace first room) (.inl ⟨rfl,rfl⟩)
    rw [b.regs,a.regs] at fl
    have c : Changed r m root 0x2086f5 1 ((lo (stage r m) 12).setWidth 64) :=
      mov32RRRexStep o loc 0x44 0xe1 (by decide) rfl b2086f2
    have d : Changed r (m+1) root 0x2086fc 1
        (BitVec.ofInt 64 ((reg (stage r (m+1)) 1).toInt * 1000000)) :=
      imul64Imm32Step o c.dest 0x48 0xc9 (by decide) rfl 1000000 b2086f5
    have e := pollAdd o d.dest b2086fc
    have f := jump8 o e.dest 7 b2086ff (by decide)
    refine ⟨m+4,f.dest,?_,(first.trans fl).trans (.plain ((c.still.trans d.still).trans (e.still.trans f.still))),?_⟩
    · rw [f.regs,e.val,d.val,c.val,lo,keep 12 (by decide),b.regs,a.regs,d.other 0 (by decide),
        c.other 0 (by decide),now]; rfl
    · intro j hj
      have ne : j ≠ 1 := by intro eq; subst j; exact absurd hj (by decide)
      rw [f.regs,e.other j ne,d.other j ne,c.other j ne,keep j hj,b.regs,a.regs]

theorem sysPoll_deadline (o : Ordinary r) (h : Reached r k root 0x2086de)
    (proc : reg (stage r k) 14 = Roles.procAddr who) (live : LiveTables (r.state k).cpu.external)
    (clock : ClockReady r k) (room : Space (r.state k).cpu.external (reg (stage r k) 4) 3) :
    ∃ l, Reached r l root 0x20870f ∧
      memLoad (r.state l).cpu.external (pollDeadlineAddr who) 64 =
        pollDeadline (r.state k).cpu.external who (lo (stage r k) 12) (clockSample r (k+5)) ∧
      Flow r k l (PollWrites (reg (stage r k) 4) who) ∧
      ∀ j, callee j → reg (stage r l) j = reg (stage r k) j := by
  have bd := pollDeadlineBound who
  have state : 0x20d000 ≤ (Roles.procAddr who+0x2b0).toNat ∧
      (Roles.procAddr who+0x2b0).toNat + 4 ≤ 0x222ae0 :=
    (by decide : ∀ s : Fin 16, 0x20d000 ≤ (Roles.procAddr s+0x2b0).toNat ∧
      (Roles.procAddr s+0x2b0).toNat + 4 ≤ 0x222ae0) who
  obtain ⟨a,f⟩ := Dispatch.cmpMem32Step (a := Roles.procAddr who+0x2b0) o h 0x41 (by decide)
    (.base 14 (.d32 0x2b0)) (by decide) rfl rfl 2 b2086de
    (by change reg (stage r k) 14 + 0x2b0 = _; rw [proc]) (live.backed state.1 state.2)
  have z : cc (stage r (k+1)) 4 = (memLoad (r.state k).cpu.external (Roles.procAddr who+0x2b0) 32 == 2) := by
    rw [cc,f,condHolds_4,cmpSpec_ZF]; rfl
  have b := cond8 o a.dest 4 0x27 _ z b2086e6 (by decide)
  have st := a.still.trans b.still
  have pc := b.dest
  unfold pollDeadline
  by_cases retry : memLoad (r.state k).cpu.external (Roles.procAddr who+0x2b0) 32 = 2
  · rw [ite_eq_left retry]; rw [beq_iff_eq.mpr retry] at pc
    exact ⟨_,pc,stillMemLoadEq st _ _ (by omega),.plain st,fun i _ => (b.regs i).trans (a.regs i)⟩
  rw [ite_eq_right retry]; rw [beq_eq_false_iff_ne.mpr retry] at pc
  obtain ⟨l,dest,val,fl,keep⟩ := pollFresh o pc (clock.stack (sp := 0) (.plain st)) (by
    rw [b.regs,a.regs]; exact room.move (fun _ c => c.transport st.frame))
  rw [b.regs,a.regs] at fl
  rw [lo,b.regs,a.regs] at val
  have before := (Flow.plain st).trans fl
  have addr : (AddrMode.base 14 (.d32 0x300)).addr (stage r l) 0x20870f = pollDeadlineAddr who := by
    change reg (stage r l) 14 + 0x300 = _
    rw [keep 14 (by decide),b.regs,a.regs,proc]; rfl
  obtain ⟨done,mem',_,_,regs,write⟩ := Trap.store64Step o dest 0x49 (by decide) (.base 14 (.d32 0x300))
    (by decide) rfl rfl 1 b208708 addr ((live.flow before).writable (by omega) (by omega)) (by omega)
  refine ⟨l+1,done,?_,before.join write,fun j hj => by rw [regs,keep j hj,b.regs,a.regs]⟩
  exact (memLoad_after_store_self mem' (by omega) (by decide) (by decide)).trans val

structure PollSaved (m : Ram) (sp buf tmo : Word) (n : Nat) : Prop where
  time : Contains m (sp+272) tmo
  dest : Contains m (sp+280) buf
  size : Contains m (sp+288) (num (n*8))

def PollLocals (sp x : Word) := StackPart sp x ∨ (sp.toNat+264 ≤ x.toNat ∧ x.toNat < sp.toNat+296)

variable {tmo : Word}

private theorem pollCell {off : Nat} (b : StackCopy.LocalBuffer mem sp 296) (le : off+8 ≤ 296) :
    Cell mem (sp+num off) := (b.part off 8 le rfl).cell

private theorem pollAddNat (b : StackCopy.LocalBuffer mem sp 296) (off : Nat) (lt : off < 296) :
    (sp+num off).toNat = sp.toNat+off := b.addr lt

private theorem pollSaveWord (o : Ordinary r) (h : Reached r k root p)
    (rex : UInt8) (hr : RexWPrefix rex.toBitVec) (src : BitVec 3) (delta : BitVec 8) (hx : rexX rex.toBitVec = 0) (hb : rexB rex.toBitVec = 0)
    (bs : Slice p (rex :: 0x89 :: (AddrMode.base 5 (.d8 delta)).modrm src :: (AddrMode.base 5 (.d8 delta)).tail))
    (bp : reg (stage r k) 5 = sp+336) (off : Nat) (good : (336 : Word) + delta.signExtend 64 = num off)
    (le : off+8 ≤ 296) (b : StackCopy.LocalBuffer (r.state k).cpu.external sp 296) :
    Reached r (k+1) root (p+4) ∧ (∀ j, reg (stage r (k+1)) j = reg (stage r k) j) ∧
    Flow r k (k+1) (RangeMask (sp+num off) 8) ∧
    Contains (r.state (k+1)).cpu.external (sp+num off) (reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)) := by
  have cell := pollCell b le
  have addr : (AddrMode.base 5 (.d8 delta)).addr (stage r k) (p+4) = sp+num off := by
    change reg (stage r k) 5 + delta.signExtend 64 = _
    rw [bp,BitVec.add_assoc,good]
  obtain ⟨pc,mem',_,_,regs,fl⟩ := Trap.store64Step o h rex hr (.base 5 (.d8 delta)) (by exact ⟨by decide,by intro bad; contradiction⟩)
    hx hb src bs addr cell.writable cell.hi
  exact ⟨pc,regs,fl,fl.cell cell,memLoad_after_store_self mem' cell.hi (by decide) (by decide)⟩

private theorem pollDisjoint {off z : Nat} {v : Word}
    (b : StackCopy.LocalBuffer (r.state k).cpu.external sp 296)
    (c : Contains (r.state k).cpu.external (sp+num off) v)
    (fl : Flow r k l (RangeMask (sp+num z) 8)) (a1 : off+8 ≤ 296) (a2 : z+8 ≤ 296)
    (sep : off+8 ≤ z ∨ z+8 ≤ off) :
    Contains (r.state l).cpu.external (sp+num off) v := by
  apply flowContains fl c
  intro j lt hit
  have at1 := pollAddNat b off (by omega)
  have at2 := pollAddNat b z (by omega)
  have hi := c.hi
  have x := small_add (a := sp+num off) (i := j) (by omega)
  unfold RangeMask at hit; omega

private theorem pollLocal {off : Nat} (b : StackCopy.LocalBuffer (r.state k).cpu.external sp 296)
    (fl : Flow r k l (RangeMask (sp+num off) 8)) (low : 264 ≤ off) (hi : off+8 ≤ 296) :
    Flow r k l (PollLocals sp) := by
  have pos := pollAddNat b off (by omega)
  apply fl.allow
  intro x hit
  exact .inr (by unfold RangeMask at hit; omega)

theorem sysPoll_spill (o : Ordinary r) (h : Reached r k root 0x20870f)
    (bp : reg (stage r k) 5 = sp+336) (tm : reg (stage r k) 12 = tmo) (dest : reg (stage r k) 3 = buf)
    (bytes : reg (stage r k) 15 = num (n*8)) (area : StackCopy.LocalBuffer (r.state k).cpu.external sp 296) :
    Reached r (k+3) root 0x20871b ∧ PollSaved (r.state (k+3)).cpu.external sp buf tmo n ∧
    Flow r k (k+3) (PollLocals sp) ∧ ∀ j, reg (stage r (k+3)) j = reg (stage r k) j := by
  obtain ⟨loc1,r1,f1,c1⟩ := pollSaveWord o h 0x4c (by decide) 4 0xc0 rfl rfl b20870f bp 272 rfl (by decide) area
  have a1 := area.move f1
  obtain ⟨loc2,r2,f2,c2⟩ := pollSaveWord o loc1 0x4c (by decide) 7 0xd0 rfl rfl b208713
    ((r1 5).trans bp) 288 rfl (by decide) a1
  have a2 := a1.move f2
  obtain ⟨loc3,r3,f3,c3⟩ := pollSaveWord o loc2 0x48 (by decide) 3 0xc8 rfl rfl b208717
    ((r2 5).trans ((r1 5).trans bp)) 280 rfl (by decide) a2
  have ct := pollDisjoint a1 c1 f2 (by decide) (by decide) (by decide)
  have ct' := pollDisjoint a2 ct f3 (by decide) (by decide) (by decide)
  have cs := pollDisjoint a2 c2 f3 (by decide) (by decide) (by decide)
  change Contains _ _ (reg (stage r k) 12) at ct'
  change Contains _ _ (reg (stage r (k+1)) 15) at cs
  change Contains _ _ (reg (stage r (k+2)) 3) at c3
  rw [tm] at ct'
  rw [r1,bytes] at cs
  rw [r2,r1,dest] at c3
  exact ⟨loc3,⟨ct',c3,cs⟩,((pollLocal area f1 (by decide) (by decide)).trans
    (pollLocal a1 f2 (by decide) (by decide))).trans (pollLocal a2 f3 (by decide) (by decide)),
    fun j => by rw [r3,r2,r1]⟩

theorem pollSavedKeep (saved : PollSaved (r.state k).cpu.external sp buf tmo n)
    (b : StackCopy.LocalBuffer (r.state k).cpu.external sp 296)
    (fl : Flow r k l P) (off : ∀ x, sp.toNat+272 ≤ x.toNat → x.toNat < 0x1600000 → ¬ P x) :
    PollSaved (r.state l).cpu.external sp buf tmo n := by
  have eq : Pipes.Above (r.state l).cpu.external (r.state k).cpu.external (sp+272) := by
    intro x ge hi
    have pos : (sp+272).toNat = sp.toNat+272 := pollAddNat b 272 (by decide)
    exact fl.frame _ (.inl hi) (off x (by omega) hi)
  have a : (sp+272).toNat = sp.toNat+272 := pollAddNat b 272 (by decide)
  have c : (sp+280).toNat = sp.toNat+280 := pollAddNat b 280 (by decide)
  have d : (sp+288).toNat = sp.toNat+288 := pollAddNat b 288 (by decide)
  exact ⟨saved.time.above (Nat.le_refl _) eq,saved.dest.above (by omega) eq,saved.size.above (by omega) eq⟩

structure PollInitial (r : KernelRun) (k l : Nat) (root sp buf tmo : Word) (who : Fin 16) (n : Nat) : Prop where
  dest : Reached r l root (if n = 0 then 0x20886a else 0x20877c)
  ptr : reg (stage r l) 4 = sp
  bp : reg (stage r l) 5 = sp+336
  proc : reg (stage r l) 14 = Roles.procAddr who
  size : reg (stage r l) 13 = num n
  ready : reg (stage r l) 15 = 0
  active : 0 < n → reg (stage r l) 12 = 0
  saved : PollSaved (r.state l).cpu.external sp buf tmo n
  flow : Flow r k l (PollLocals sp)

theorem sysPoll_setup_full (o : Ordinary r) (h : Reached r k root 0x20870f)
    (ptr : reg (stage r k) 4 = sp) (bp : reg (stage r k) 5 = sp+336)
    (proc : reg (stage r k) 14 = Roles.procAddr who) (tm : reg (stage r k) 12 = tmo)
    (dest : reg (stage r k) 3 = buf) (count : reg (stage r k) 13 = num n)
    (bytes : reg (stage r k) 15 = num (n*8)) (cap : n ≤ 32)
    (area : StackCopy.LocalBuffer (r.state k).cpu.external sp 296) :
    ∃ l, PollInitial r k l root sp buf tmo who n ∧
      (0 < n → Contains (r.state l).cpu.external (sp+264) (num n)) := by
  obtain ⟨loc,saved,fl,keep⟩ := sysPoll_spill o h bp tm dest bytes area
  obtain ⟨a,z,_⟩ := test64SelfStep o loc 0x4d 0xed (by decide) rfl rfl b20871b
  have test : cc (stage r (k+4)) 4 = decide (n = 0) := by
    rw [z]; change decide (reg (stage r (k+3)) 13 = 0) = _
    rw [keep,count]
    by_cases zero : n = 0
    · subst n; rfl
    have nz : num n ≠ 0 := by
      intro e
      have eq := congrArg BitVec.toNat e
      rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at eq
      exact zero eq
    rw [decide_eq_false nz,decide_eq_false zero]
  have b := cond32 o a.dest 4 0x143 _ test b20871e (by decide)
  have pc := b.dest
  have keep' (j : BitVec 5) : reg (stage r (k+5)) j = reg (stage r k) j := by rw [b.regs,a.regs,keep]
  have st := a.still.trans b.still
  by_cases zero : n = 0
  · rw [decide_eq_true zero] at pc
    have c : Changed r (k+5) root 0x20886a 15 0 := xor32SelfRexStep o pc 0x45 0xff (by decide) rfl rfl b208867
    have tail : Flow r (k+3) (k+6) (fun _ => False) := .plain (st.trans c.still)
    refine ⟨k+6,⟨by rw [ite_eq_left zero]; exact c.dest,?_,?_,?_,?_,c.val,by omega,
      pollSavedKeep saved (area.move fl) tail (fun _ _ _ => id),fl.trans (.plain (st.trans c.still))⟩,by omega⟩
    · rw [c.other 4 (by decide),keep',ptr]
    · rw [c.other 5 (by decide),keep',bp]
    · rw [c.other 14 (by decide),keep',proc]
    · rw [c.other 13 (by decide),keep',count]
  rw [decide_eq_false zero] at pc
  have c : Changed r (k+5) root 0x208727 12 0 := xor32SelfRexStep o pc 0x45 0xe4 (by decide) rfl rfl b208724
  have d : Changed r (k+6) root 0x20872a 15 0 := xor32SelfRexStep o c.dest 0x45 0xff (by decide) rfl rfl b208727
  have tail : Flow r (k+3) (k+7) (StackPart sp) := .plain (st.trans (c.still.trans d.still))
  have pres (j : BitVec 5) (j12 : j ≠ 12) (j15 : j ≠ 15) :
      reg (stage r (k+7)) j = reg (stage r k) j := by
    rw [d.other j j15,c.other j j12,keep']
  have b7 := (area.move fl).move tail
  obtain ⟨pc',regs',write,spill⟩ := pollSaveWord o d.dest 0x4c (by decide) 5 0xb8 rfl rfl b20872a
    ((pres 5 (by decide) (by decide)).trans bp) 264 rfl (by decide) b7
  have e := jump8 o pc' 0x4c b20872e (by decide)
  have rest := tail.join (write.trans (.plain e.still))
  have saved' := pollSavedKeep saved (area.move fl) rest (fun x ge _ hit => by
    have p := pollAddNat b7 264 (by decide)
    rcases hit with st | rg
    · have := st.2; omega
    · unfold RangeMask at rg; omega)
  change Contains _ (sp+264) (reg (stage r (k+7)) 13) at spill
  rw [pres 13 (by decide) (by decide),count] at spill
  refine ⟨k+9,⟨by rw [ite_eq_right zero]; exact e.dest,?_,?_,?_,?_,?_,?_,saved',
    ((fl.trans (tail.allow (fun _ => Or.inl))).trans (pollLocal b7 write (by decide) (by decide))).trans (.plain e.still)⟩,fun _ => spill.move e.still.frame⟩
  · rw [e.regs,regs',pres 4 (by decide) (by decide),ptr]
  · rw [e.regs,regs',pres 5 (by decide) (by decide),bp]
  · rw [e.regs,regs',pres 14 (by decide) (by decide),proc]
  · rw [e.regs,regs',pres 13 (by decide) (by decide),count]
  · rw [e.regs,regs',d.val]
  · intro; rw [e.regs,regs',d.other 12 (by decide),c.val]

theorem pollBase (h : reg (stage r k) 5 + 0xfffffffffffffeb0 = sp) :
    reg (stage r k) 5 = sp+336 := by
  rw [←h,BitVec.add_assoc]; exact (BitVec.add_zero _).symm

def pollUser (m : Ram) (who : Fin 16) (buf : Word) := pollItem m who (Transfer.userAt (Transfer.homeOf who) buf)

structure PollOutputWith (m : Ram) (base : Word) (initial : Ram) (who : Fin 16) (buf : Word) (n : Nat)
    (answers : Nat → BitVec 32) : Prop where
  fields : ∀ j < n, ∀ off bits : Nat, off+bits/8 ≤ 6 →
    memLoad m (pollAt base j + num off) bits =
    memLoad initial (pollAt (Transfer.userAt (Transfer.homeOf who) buf) j + num off) bits
  results : ∀ j < n, memLoad m (pollAt base j+6) 16 = (answers j).setWidth 16

abbrev PollOutput (m : Ram) (base : Word) (initial : Ram) (who : Fin 16) (buf : Word) (n : Nat) :=
  PollOutputWith m base initial who buf n (pollUser initial who buf)

def pollWait (tmo ready deadline now : Word) : Prop :=
  tmo.setWidth 32 ≠ 0 ∧ ready = 0 ∧ now.toNat < deadline.toNat

instance (tmo ready deadline now : Word) : Decidable (pollWait tmo ready deadline now) := by
  unfold pollWait; infer_instance

structure PollBranch (r : KernelRun) (k j l : Nat) (root sp tmo ready deadline : Word)
    (sample : Nat → Word) : Prop where
  gate : j = k+2 ∨ j = k+4
  clock : tmo.setWidth 32 ≠ 0 → ready = 0 → Reached r (j+1) root 0x206d60
  dest : Reached r l root (if pollWait tmo ready deadline (sample (j+1)) then 0x2088b4 else 0x20888f)
  block : pollWait tmo ready deadline (sample (j+1)) → reg (stage r l) 0 = parked
  flow : Flow r k l (StackPart sp)
  keep : ∀ j, callee j → reg (stage r l) j = reg (stage r k) j

private theorem pollSmall (h : Contains mem a tmo) :
    Backed mem a 4 ∧ memLoad mem a 32 = tmo.setWidth 32 := by
  have := h.hi
  have l := h.lo
  refine ⟨⟨by omega,Nat.le_trans (by omega : a.toNat + 4 ≤ 0x1600000) (by decide),fun j hj => h.live j (by omega)⟩,?_⟩
  rw [←h.value,BitVec.setWidth_eq_extractLsb' (by decide),
    Refine.extractLsb'_memLoad mem a 0 32 (by decide) (by decide) (by decide)]
  simp

theorem sysPoll_decide (o : Ordinary r) (h : Reached r k root 0x20886a)
    (clock : ClockReady r k) (ptr : reg (stage r k) 4 = sp)
    (bp : reg (stage r k) 5 = sp+336) (proc : reg (stage r k) 14 = Roles.procAddr who)
    (tm : Contains (r.state k).cpu.external (sp+272) tmo)
    (dl : memLoad (r.state k).cpu.external (pollDeadlineAddr who) 64 = deadline)
    (live : LiveTables (r.state k).cpu.external) (room : Space (r.state k).cpu.external sp 3) :
    ∃ j l, PollBranch r k j l root sp tmo (reg (stage r k) 15) deadline (clockSample r) := by
  have atTm : reg (stage r k) 5 + 0xffffffffffffffc0 = sp+272 := by rw [bp,BitVec.add_assoc]; rfl
  obtain ⟨rd,v⟩ := pollSmall tm
  obtain ⟨j,time,st,keep,pc⟩ := sysPoll_clock_gate (tmo := tmo.setWidth 32) o h
    (by rw [atTm]; exact rd) (by rw [atTm]; exact v)
  by_cases test : tmo.setWidth 32 ≠ 0 ∧ reg (stage r k) 15 = 0
  · rw [ite_eq_left test] at pc
    have atCall : reg (stage r j) 4 = sp := (keep 4).trans ptr
    have avail := room.move (fun _ c => c.transport st.frame)
    have clockPc : Reached r (j+1) root 0x206d60 :=
      (show Pushed r j root 0x206d60 (sp-8) 0x20887a from
        call o pc (by rw [atCall]) avail.fst 0xffffe4e6 b208875 (by decide)).dest
    obtain ⟨m,loc,now,fl,calleeSaved⟩ := pollClockCall (ret := 0x20887a) o pc (clock.stack (sp := sp) (.plain st))
      (by rw [atCall]; exact avail) (.inr ⟨rfl,rfl⟩)
    rw [atCall] at fl
    have front : Flow r k m (StackPart sp) := (Flow.plain st).trans fl
    have addr : (AddrMode.base 14 (.d32 0x300)).addr (stage r m) 0x208881 = pollDeadlineAddr who := by
      change reg (stage r m) 14 + 0x300 = _
      rw [calleeSaved 14 (by decide),keep,proc]; rfl
    have bd := pollDeadlineBound who
    obtain ⟨a,fa⟩ := StackCopy.compareRax o loc (.base 14 (.d32 0x300)) (by decide) rfl rfl b20887a addr
      ((live.flow front).backed (by omega) (by omega))
    have ge : cc (stage r (m+1)) 3 = !(decide ((clockSample r (j+1)).toNat < deadline.toNat)) := by
      rw [cc,fa,condHolds_3,Refine.cmpSpec_CF,now,flowMemLoadEq front _ _ (by omega) (by
        intro i lt hit
        have := small_add (a := pollDeadlineAddr who) (i := i) (by omega)
        have := hit.1; omega),dl]
    have b := cond8 o a.dest 3 12 _ ge b208881 (by decide)
    have next := b.dest
    have pre := front.trans (.plain (a.still.trans b.still))
    have pres (i : BitVec 5) (hi : callee i) : reg (stage r (m+2)) i = reg (stage r k) i := by
      rw [b.regs,a.regs,calleeSaved i hi,keep]
    by_cases lt : (clockSample r (j+1)).toNat < deadline.toNat
    · rw [decide_eq_true lt] at next
      have c : Changed r (m+2) root 0x20888d 0 parked :=
        Dispatch.mov64Imm64Step o next 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide) parked b208883
      have d := jump8 o c.dest 0x25 b20888d (by decide)
      refine ⟨j,m+4,time,fun _ _ => clockPc,?_,fun _ => (d.regs 0).trans c.val,
        pre.trans (.plain (c.still.trans d.still)),?_⟩
      · rw [ite_eq_left ⟨test.1,test.2,lt⟩]; exact d.dest
      · intro i hi
        have ne : i ≠ 0 := by intro eq; subst i; exact absurd hi (by decide)
        rw [d.regs,c.other i ne,pres i hi]
    · rw [decide_eq_false lt] at next
      refine ⟨j,m+2,time,fun _ _ => clockPc,?_,fun y => False.elim (lt y.2.2),pre,pres⟩
      rw [ite_eq_right (fun y => lt y.2.2)]; exact next
  · rw [ite_eq_right test] at pc
    refine ⟨j,j,time,fun nz z => False.elim (test ⟨nz,z⟩),?_,fun y => False.elim (test ⟨y.1,y.2.1⟩),
      .plain st,fun i _ => keep i⟩
    rw [ite_eq_right (fun y => test ⟨y.1,y.2.1⟩)]; exact pc

theorem pollSend (o : Ordinary r) (h : Reached r k root 0x20888f)
    (ptr : reg (stage r k) 4 = sp) (bp : reg (stage r k) 5 = sp+336)
    (proc : reg (stage r k) 14 = Roles.procAddr who)
    (saved : PollSaved (r.state k).cpu.external sp buf tmo n)
    (room : Cell (r.state k).cpu.external (sp-8)) :
    AtCall r (k+5) root 0x205b90 0x2088a6 (sp-8) (Roles.procAddr who) buf sp (num (n*8)) ∧
    Flow r k (k+5) (StackPart sp) ∧ reg (stage r (k+5)) 15 = reg (stage r k) 15 := by
  have a : Changed r k root 0x208896 2 (reg (stage r k) 5 + 0xfffffffffffffeb0) :=
    lea64Step o h 0x48 (by decide) 2 (.base 5 (.d32 0xfffffeb0)) (by decide) rfl rfl b20888f
  have b : Changed r (k+1) root 0x208899 7 (reg (stage r (k+1)) 14) :=
    mov64RRStep o a.dest 0x4c 0xf7 (by decide) rfl b208896
  have ptr' := saved.dest.move (a.still.trans b.still).frame
  have addr : (AddrMode.base 5 (.d8 0xc8)).addr (stage r (k+2)) 0x20889d = sp+280 := by
    change reg (stage r (k+2)) 5 + 0xffffffffffffffc8 = _
    rw [b.other 5 (by decide),a.other 5 (by decide),bp,BitVec.add_assoc]; rfl
  have c : Changed r (k+2) root 0x20889d 6 (memLoad (r.state (k+2)).cpu.external (sp+280) 64) :=
    Dispatch.load64Step o b.dest 0x48 (by decide) 6 (.base 5 (.d8 0xc8)) (by decide) rfl rfl b208899 addr ptr'.writable.toBacked
  have st := (a.still.trans b.still).trans c.still
  have size := saved.size.move st.frame
  have ad : (AddrMode.base 5 (.d8 0xd0)).addr (stage r (k+3)) 0x2088a1 = sp+288 := by
    change reg (stage r (k+3)) 5 + 0xffffffffffffffd0 = _
    rw [c.other 5 (by decide),b.other 5 (by decide),a.other 5 (by decide),bp,BitVec.add_assoc]; rfl
  have d : Changed r (k+3) root 0x2088a1 1 (memLoad (r.state (k+3)).cpu.external (sp+288) 64) :=
    Dispatch.load64Step o c.dest 0x48 (by decide) 1 (.base 5 (.d8 0xd0)) (by decide) rfl rfl b20889d ad size.writable.toBacked
  have s := st.trans d.still
  have pos : reg (stage r (k+4)) 4 = sp := by
    rw [d.other 4 (by decide),c.other 4 (by decide),b.other 4 (by decide),a.other 4 (by decide),ptr]
  have e : Pushed r (k+4) root 0x205b90 (sp-8) 0x2088a6 :=
    call o d.dest (by rw [pos]) (room.transport s.frame) 0xffffd2ea b2088a1 (by decide)
  refine ⟨⟨e.dest,e.ptr,e.keep e.entry,e.top,?_,?_,?_,?_⟩,(Flow.plain s).trans (Flow.push e (sub8Bound room)),?_⟩
  · rw [e.regs 7 (by decide),d.other 7 (by decide),c.other 7 (by decide),b.val,a.other 14 (by decide),proc]
  · rw [e.regs 6 (by decide),d.other 6 (by decide),c.val]; exact ptr'.value
  · rw [e.regs 2 (by decide),d.other 2 (by decide),c.other 2 (by decide),b.other 2 (by decide),a.val,bp,BitVec.add_assoc]
    exact BitVec.add_zero _
  · rw [e.regs 1 (by decide),d.val]; exact size.value
  · rw [e.regs 15 (by decide),d.other 15 (by decide),c.other 15 (by decide),b.other 15 (by decide),a.other 15 (by decide)]

private theorem pollFaultValue (o : Ordinary r) (h : Reached r k root 0x2088a9) :
    Changed r k root 0x2088b0 0 0xfffffffffffffff2 ∧ flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2088b0
    (mov_r64_imm32_effect_step 0x2088a9 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    (mov_r64_imm32_effect_exact 0x2088a9 0x48 0xc0 (by decide) rfl rfl 0xfffffff2)
    h.pc b2088a9 rfl rfl
  refine ⟨Fetched.change step o e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact e.agrees.agree .flags (by change Component.flags ∉ [Component.reg 0,.rip]; simp) rfl

theorem pollCopyDone (o : Ordinary r) (h : Reached r k root 0x2088a6)
    (ptr : reg (stage r k) 4 = sp) (ax : reg (stage r k) 0 = 0) :
    Reached r (k+3) root 0x2088b4 ∧ reg (stage r (k+3)) 4 = sp ∧
    reg (stage r (k+3)) 0 = reg (stage r k) 15 ∧ Flow r k (k+3) (StackPart sp) := by
  obtain ⟨a,z,_⟩ := test64SelfStep o h 0x48 0xc0 (by decide) rfl rfl b2088a6
  obtain ⟨v,f⟩ := pollFaultValue o a.dest
  have eq : cc (stage r (k+2)) 4 = true := by
    rw [cc,f,←cc,z]
    change decide (reg (stage r k) 0 = 0) = true
    rw [ax]; decide
  have b := pollRetval o v.dest b2088b0
  refine ⟨b.dest,?_,?_,.plain ((a.still.trans v.still).trans b.still)⟩
  · rw [b.other 4 (by decide),v.other 4 (by decide),a.regs,ptr]
  · rw [b.val,eq,ite_eq_left rfl,v.other 15 (by decide),a.regs]

theorem PollOutputWith.copy {answers : Nat → BitVec 32} {initial : Ram} (out : PollOutputWith mem sp initial who buf n answers)
    (dest : Word) (m : Ram)
    (eq : ∀ i < n*8, m[dest+num i]? = mem[sp+num i]?) :
    PollOutputWith m dest initial who buf n answers := by
  have read (j : Nat) (hj : j < n) (off bits : Nat) (le : off+bits/8 ≤ 8) :
      memLoad m (pollAt dest j + num off) bits = memLoad mem (pollAt sp j + num off) bits := by
    apply StackCopy.loadBytes
    intro i hi
    simp only [pollAt,BitVec.add_assoc,num_add]
    exact eq _ (by omega)
  exact ⟨fun j hj off bits le => (read j hj off bits (by omega)).trans (out.fields j hj off bits le),
    fun j hj => (read j hj 6 16 (by decide)).trans (out.results j hj)⟩

theorem PollTables.writes (fl : Flow r k l (PollWrites sp who)) :
    PollTables (r.state k).cpu.external (r.state l).cpu.external := by
  intro x _ hi off
  exact fl.frame _ (.inl (by omega)) (fun hit =>
    hit.elim (fun st => by have := st.1; omega) (off who))

variable {entry start : Nat}

theorem pollFields (input : StackCopy.InputArray r entry k sp buf who (n*8))
    (j : Nat) (lt : j < n) (off bits : Nat) (le : off+bits/8 ≤ 6) :
    memLoad (r.state k).cpu.external (pollAt sp j + num off) bits =
    memLoad (r.state entry).cpu.external (pollAt (Transfer.userAt (Transfer.homeOf who) buf) j + num off) bits := by
  rw [pollAt,pollAt,BitVec.add_assoc,BitVec.add_assoc,num_add]
  exact input.word (8*j+off) bits (by omega)

theorem pollFdEq (input : StackCopy.InputArray r entry k sp buf who (n*8))
    (j : Nat) (lt : j < n) :
    memLoad (r.state k).cpu.external (pollAt sp j) 32 =
    memLoad (r.state entry).cpu.external (pollAt (Transfer.userAt (Transfer.homeOf who) buf) j) 32 :=
  input.word (8*j) 32 (by omega)

theorem pollFoldEq {f g : Nat → BitVec 32} (eq : ∀ i < n, f i = g i) :
    pollCount f n = pollCount g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pollCount,pollCount,eq n (by omega),ih (fun j lt => eq j (by omega))]

structure PollScannedWith (r : KernelRun) (entry k l : Nat) (root sp buf : Word) (who : Fin 16) (n : Nat)
    (answers : Nat → BitVec 32) : Prop where
  dest : Reached r l root 0x20886a
  ptr : reg (stage r l) 4 = sp
  bp : reg (stage r l) 5 = sp+336
  proc : reg (stage r l) 14 = Roles.procAddr who
  ready : reg (stage r l) 15 = num (pollCount answers n)
  out : PollOutputWith (r.state l).cpu.external sp (r.state entry).cpu.external who buf n answers
  flow : Flow r k l (PollStack sp n)

abbrev PollScanned (r : KernelRun) (entry k l : Nat) (root sp buf : Word) (who : Fin 16) (n : Nat) :=
  PollScannedWith r entry k l root sp buf who n (pollUser (r.state entry).cpu.external who buf)

theorem sysPoll_scan (o : Ordinary r) (pre : PollInitial r start k root sp buf tmo who n)
    (cap : n ≤ 32) (input : StackCopy.InputArray r entry k sp buf who (n*8))
    (eq : PollTables (r.state entry).cpu.external (r.state k).cpu.external)
    (live : LiveTables (r.state k).cpu.external) (links : PollLinks (r.state entry).cpu.external)
    (deny : PollAllowed (r.state entry).cpu.external who (Transfer.userAt (Transfer.homeOf who) buf) n) :
    ∃ l, PollScanned r entry k l root sp buf who n := by
  have pc := pre.dest
  by_cases zero : n = 0
  · subst n
    exact ⟨k,pc,pre.ptr,pre.bp,pre.proc,pre.ready,⟨fun _ bad => by omega,fun _ bad => by omega⟩,.refl⟩
  rw [ite_eq_right zero] at pc
  have pos := Nat.pos_of_ne_zero zero
  have ix := pre.active pos
  have ok : PollAllowed (r.state k).cpu.external who sp n := by
    intro j lt net
    rw [pollFdEq input j lt] at net
    exact pollNoNet eq (deny j lt net)
  have bp : reg (stage r k) 5 + 0xfffffffffffffeb0 = sp := by
    rw [pre.bp,BitVec.add_assoc]; exact BitVec.add_zero _
  obtain ⟨m,done⟩ := sysPoll_loop o pc pre.ptr bp pre.proc ix pre.size pre.ready pos cap input.area
    live (eq.links links) ok
  have dest := done.dest
  rw [ite_eq_left rfl] at dest
  have item (j : Nat) (lt : j < n) :
      pollItem (r.state k).cpu.external who sp j = pollUser (r.state entry).cpu.external who buf j := by
    unfold pollUser pollItem
    rw [eq.value,pollFdEq input j lt]
    have same := pollFields input j lt 4 16 (by decide)
    exact congrArg (pollValue _ _ _) same
  have out : PollOutput (r.state m).cpu.external sp (r.state entry).cpu.external who buf n := by
    refine ⟨fun j lt off bits le => (done.fields j lt off bits le).trans (pollFields input j lt off bits le),?_⟩
    intro j lt; rw [done.results j lt,item j lt]
  refine ⟨m,dest,done.ptr,pollBase done.bp,done.proc,?_,out,done.flow⟩
  rw [done.ready,pollFoldEq item]

def pollReady (r : KernelRun) (k : Nat) (who : Fin 16) (buf : Word) (n : Nat) : Word :=
  num (pollCount (pollUser (r.state k).cpu.external who buf) n)

def pollLimit (r : KernelRun) (k : Nat) (who : Fin 16) (sample : Nat → Word) (start : Nat) :=
  pollDeadline (r.state k).cpu.external who (lo (stage r k) 1) (sample (start+5))

end JobChannel.HTTPS.Agent.Low
