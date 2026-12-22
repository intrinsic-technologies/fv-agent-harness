import Harness.Proofs.PollOps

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

variable {a : Word} {idx : Fin 128} {pipe : Fin 16} {events v : BitVec 32}

def PollLinks (m : Ram) : Prop :=
  ∀ i : Fin 128, ofileKind m i = 3 ∨ ofileKind m i = 4 → (ofileIdx m i).toNat < 16

def pollPipe (m : Ram) (i : Fin 128) : Fin 16 := ⟨(ofileIdx m i).toNat % 16,Nat.mod_lt _ (by decide)⟩

def pollFile (m : Ram) (i : Fin 128) (ev : BitVec 32) : BitVec 32 :=
  let p := pollPipe m i
  pollMask ev (if ofileKind m i = 4 then pollWriteBits (pipeCount m p) (pipeReaders m p)
    else if ofileKind m i = 3 then pollReadBits (pipeCount m p) (pipeWriters m p) else 5)

def pollDeadlineAddr (who : Fin 16) := Roles.procAddr who + 0x300

theorem pollDeadlineBound (slot : Fin 16) : 0x20d210 ≤ (pollDeadlineAddr slot).toNat ∧
    (pollDeadlineAddr slot).toNat + 8 ≤ 0x211d60 := by
  revert slot; decide

def PollTables (m m' : Ram) : Prop :=
  ∀ x : Word, 0x20d000 ≤ x.toNat → x.toNat < 0x222ae0 →
    (∀ s, ¬ RangeMask (pollDeadlineAddr s) 8 x) → m'[x]? = m[x]?

theorem pollDeadlinePos (s : Fin 16) :
    (pollDeadlineAddr s).toNat = 0x20d210 + s.val * 0x390 + 0x300 := by revert s; decide

theorem pollField_off {slot : Fin 16} {x : Word}
    (low : (Roles.procAddr slot).toNat ≤ x.toNat)
    (high : x.toNat < (Roles.procAddr slot).toNat + 0x390)
    (sep : x.toNat < (Roles.procAddr slot).toNat + 0x300 ∨
      (Roles.procAddr slot).toNat + 0x308 ≤ x.toNat) :
    ∀ s, ¬ RangeMask (pollDeadlineAddr s) 8 x := by
  intro s hit
  have pos := Dispatch.procAddr_val slot
  have addr := pollDeadlinePos s
  unfold RangeMask at hit
  rcases Nat.lt_trichotomy s.val slot.val with h | h | h <;> omega

variable {mem mem' : Ram}

theorem PollTables.stack (fl : Flow r k l (StackPart sp)) :
    PollTables (r.state k).cpu.external (r.state l).cpu.external := by
  intro x _ hi _
  exact fl.frame _ (.inl (by omega)) (fun hit => by have := hit.1; omega)

theorem PollTables.read (eq : PollTables mem mem') {bits : Nat}
    (lo : 0x211d60 ≤ a.toNat) (hi : a.toNat + bits/8 ≤ 0x222ae0) :
    memLoad mem' a bits = memLoad mem a bits := by
  apply memLoad_congr
  intro j lt
  apply congrArg (fun o : Option UInt8 => o.getD 0)
  have addr := small_add (a := a) (i := j) (by omega)
  refine eq (a + BitVec.ofNat 64 j) (by omega) (by omega) ?_
  intro s hit
  have bd := pollDeadlineBound s
  unfold RangeMask at hit; omega

theorem PollTables.field (eq : PollTables mem mem') {bits : Nat} (s : Fin 16)
    (low : (Roles.procAddr s).toNat ≤ a.toNat)
    (high : a.toNat + bits/8 ≤ (Roles.procAddr s).toNat + 0x390)
    (sep : a.toNat + bits/8 ≤ (Roles.procAddr s).toNat + 0x300 ∨
      (Roles.procAddr s).toNat + 0x308 ≤ a.toNat) :
    memLoad mem' a bits = memLoad mem a bits := by
  have pos := Dispatch.procAddr_val s
  have cap := s.isLt
  apply memLoad_congr
  intro j lt
  apply congrArg (fun o : Option UInt8 => o.getD 0)
  have addr := small_add (a := a) (i := j) (by omega)
  exact eq (a + BitVec.ofNat 64 j) (by omega) (by omega)
    (pollField_off (slot := s) (by omega) (by omega) (by omega))

theorem PollTables.ofile (eq : PollTables mem mem') (i : Fin 128) :
    ofileKind mem' i = ofileKind mem i ∧ ofileIdx mem' i = ofileIdx mem i := by
  have bd := ofileAddr_bounds i
  have h4 := ofile4_toNat i
  have h8 := ofile8_toNat i
  exact ⟨eq.read (by omega) (by omega),eq.read (by omega) (by omega)⟩

theorem PollTables.pipes (eq : PollTables mem mem') (p : Fin 16) :
    pipeCount mem' p = pipeCount mem p ∧ pipeReaders mem' p = pipeReaders mem p ∧
    pipeWriters mem' p = pipeWriters mem p := by
  have bd := pipeAddr_bounds p
  have h4 := pipe4_toNat p
  have h8 := pipe8_toNat p
  have h16 := pipe16_toNat p
  exact ⟨eq.read (by omega) (by omega),eq.read (by omega) (by omega),eq.read (by omega) (by omega)⟩

theorem PollTables.links (eq : PollTables mem mem') (ok : PollLinks mem) : PollLinks mem' := by
  intro i h
  rw [(eq.ofile i).2]
  rw [(eq.ofile i).1] at h
  exact ok i h

theorem PollTables.file (eq : PollTables mem mem') (i : Fin 128) (ev : BitVec 32) :
    pollFile mem' i ev = pollFile mem i ev := by
  have slot : pollPipe mem' i = pollPipe mem i := by
    apply Fin.ext
    simp only [pollPipe,(eq.ofile i).2]
  unfold pollFile
  rw [slot,(eq.ofile i).1]
  dsimp only
  rw [(eq.pipes _).1,(eq.pipes _).2.1,(eq.pipes _).2.2]

theorem pollOne_file (o : Ordinary r) (h : Reached r k root 0x20881b)
    (ax : reg (stage r k) 0 = ofileAddr idx) (live : LiveTables (r.state k).cpu.external)
    (links : PollLinks (r.state k).cpu.external) (ev : lo (stage r k) 3 = events) :
    ∃ l, PollOne r k l root (pollFile (r.state k).cpu.external idx events) := by
  let m := (r.state k).cpu.external
  let pipe := pollPipe m idx
  have bd := ofileAddr_bounds idx
  have off := ofile4_toNat idx
  have a : Changed r k root 0x20881e 2 (num (ramReadU32 m (ofileAddr idx+4)).toNat) :=
    load32LowStep o h 2 (.base 0 (.d8 4)) (by decide) rfl rfl b20881b
      (by change reg (stage r k) 0 + 4 = _; rw [ax]) (live.backed (by omega) (by omega))
  have kind : lo (stage r (k+1)) 2 = ofileKind m idx := by
    rw [lo,a.val,num_word_eq_memLoad32,lo_of_setWidth64]; rfl
  obtain ⟨b,fb⟩ := cmp32Imm8Step o a.dest 0xfa 4 rfl rfl b20881e
  have z : cc (stage r (k+2)) 4 = (ofileKind m idx == 4) := by
    rw [cc,fb,condHolds_4,cmpSpec_ZF]
    change (lo (stage r (k+1)) 2 == 4) = _
    rw [kind]
  have c := cond32 o b.dest 4 0xffffff09 _ z b208821 (by decide)
  have st : Still r k (k+3) := (a.still.trans b.still).trans c.still
  have fl : Flow r k (k+3) (StackPart (reg (stage r k) 4)) := .plain st
  have save (i : BitVec 5) (j2 : i ≠ 2) : reg (stage r (k+3)) i = reg (stage r k) i := by
    rw [c.regs,b.regs,a.other i j2]
  have link : ofileKind m idx = 3 ∨ ofileKind m idx = 4 → (ofileIdx m idx).toNat = pipe.val :=
    fun cond => (Nat.mod_eq_of_lt (links _ cond)).symm
  change ∃ l, PollOne r k l root (pollFile m idx events)
  unfold pollFile
  dsimp only
  have pc := c.dest
  by_cases write : ofileKind m idx = 4
  · rw [beq_iff_eq.mpr write] at pc
    rw [ite_eq_left write]
    have eq := PollTables.stack fl
    obtain ⟨l,result⟩ := pollOne_pipeW (pipe := pipe) o pc ((save 0 (by decide)).trans ax) (live.flow fl)
      (by rw [(eq.ofile _).2]; exact link (.inr write))
      (events := events) (by rw [lo,save 3 (by decide)]; exact ev)
    rw [(eq.pipes _).1,(eq.pipes _).2.1] at result
    exact ⟨l,result.pre fl (fun i _ _ j2 _ => save i j2)⟩
  rw [ite_eq_right write]
  rw [beq_eq_false_iff_ne.mpr write] at pc
  have v : Changed r (k+3) root 0x20882c 1 5 :=
    mov32Imm32Step o pc 0xb9 (by unfold MovImmOpcode; decide) 5 b208827
  obtain ⟨d,fd⟩ := cmp32Imm8Step o v.dest 0xfa 3 rfl rfl b20882c
  have nz : cc (stage r (k+5)) 5 = !(ofileKind m idx == 3) := by
    rw [cc,fd,condHolds_5,cmpSpec_ZF]
    change (!(lo (stage r (k+4)) 2 == 3)) = _
    rw [lo,v.other 2 (by decide),c.regs,b.regs,←lo,kind]
  have e := cond32 o d.dest 5 0xffffff24 _ nz b20882f (by decide)
  have pre := (fl.trans (.plain v.still)).trans (.plain (d.still.trans e.still))
  have kept (i : BitVec 5) (j1 : i ≠ 1) (j2 : i ≠ 2) :
      reg (stage r (k+6)) i = reg (stage r k) i := by
    rw [e.regs,d.regs,v.other i j1,save i j2]
  have events' : lo (stage r (k+6)) 3 = events := by
    rw [lo,kept 3 (by decide) (by decide)]; exact ev
  have dest := e.dest
  by_cases read : ofileKind m idx = 3
  · rw [beq_iff_eq.mpr read] at dest
    rw [ite_eq_left read]
    have eq := PollTables.stack pre
    have result := pollOne_pipeR (pipe := pipe) o dest ((kept 0 (by decide) (by decide)).trans ax)
      (live.flow pre) (by rw [(eq.ofile _).2]; exact link (.inl read)) events'
    rw [(eq.pipes _).1,(eq.pipes _).2.2] at result
    exact ⟨_,result.pre pre (fun i _ j1 j2 _ => kept i j1 j2)⟩
  rw [beq_eq_false_iff_ne.mpr read] at dest
  rw [ite_eq_right read]
  have last := pollApply (v := 5) o dest events' (by rw [lo,e.regs,d.regs]; exact congrArg (BitVec.setWidth 32) v.val)
  exact ⟨_,last.pre pre (fun i _ j1 j2 _ => kept i j1 j2)⟩

variable {fd : Fin 32}

def pollFd (m : Ram) (slot : Fin 16) (fd : Fin 32) (ev : BitVec 32) : BitVec 32 :=
  let key := fdOfile m slot fd
  if ok : 1 ≤ key ∧ key ≤ 128 then pollFile m ⟨key-1,by omega⟩ ev else 32

theorem PollTables.descriptor (eq : PollTables mem mem') (slot : Fin 16) (fd : Fin 32) (ev : BitVec 32) :
    pollFd mem' slot fd ev = pollFd mem slot fd ev := by
  have bd := fdAddr_bounds slot fd
  have pos := Dispatch.procAddr_val slot
  have addr := fdAddr_val slot fd
  have lim := fd.isLt
  have key : fdOfile mem' slot fd = fdOfile mem slot fd :=
    congrArg BitVec.toNat (eq.field slot (by omega) (by omega) (by omega))
  unfold pollFd
  dsimp only
  split <;> split
  · rw [eq.file]
    exact congrArg (fun i => pollFile mem i ev) (Fin.ext (congrArg (· - 1) key))
  · rename_i ha hb; exact False.elim (hb (by rw [←key]; exact ha))
  · rename_i ha hb; exact False.elim (ha (by rw [key]; exact hb))
  · rfl

private theorem pollCheck (x : BitVec 16) :
    condHolds 3 (cmpSpec (((x.setWidth 64 + 0xffffffffffffff7f).setWidth 32).setWidth 64 |>.setWidth 16)
        ((0x80#8).signExtend 16)) = decide (1 ≤ x.toNat ∧ x.toNat ≤ 128) := by
  have eq : (((x.setWidth 64 + 0xffffffffffffff7f).setWidth 32).setWidth 64).setWidth 16 =
      (0xffffff7f#32 + x.setWidth 32).setWidth 16 := by
    rw [BitVec.setWidth_setWidth (by decide),BitVec.setWidth_setWidth (by decide),
      BitVec.setWidth_add _ _ (by decide),BitVec.setWidth_add _ _ (by decide),
      BitVec.setWidth_setWidth (by decide),BitVec.setWidth_setWidth (by decide),BitVec.add_comm]
    rfl
  rw [eq,fd_valid_cond,BitVec.setWidth_setWidth (by decide),BitVec.setWidth_eq]

private theorem pollFileAddress (x : BitVec 16) (ok : 1 ≤ x.toNat ∧ x.toNat ≤ 128) :
    (let j := ((x.setWidth 64).setWidth 32 - 1).setWidth 64
     ((j + (j <<< 1) + 0) <<< 3) + 0x211d60) = ofileAddr ⟨x.toNat-1,by omega⟩ := by
  let i : Fin 128 := ⟨x.toNat-1,by omega⟩
  have eq : (((x.setWidth 64).setWidth 32 - 1).setWidth 64) = num i.val := by
    have eq32 : (x.setWidth 64).setWidth 32 = BitVec.ofNat 32 (i.val+1) := by
      rw [BitVec.setWidth_setWidth (by decide)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,show i.val+1 = x.toNat by dsimp [i]; omega]
    rw [eq32,BitVec.ofNat_add]
    change ((BitVec.ofNat 32 i.val + 1) - 1).setWidth 64 = _
    rw [BitVec.add_sub_cancel]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := i.isLt; omega),num,BitVec.toNat_ofNat]
    have := i.isLt; omega
  rw [eq]
  exact (by decide : ∀ d : Fin 128, ((num d.val + (num d.val <<< 1) + 0) <<< 3) + 0x211d60 =
    ofileAddr d) i

theorem pollOne_lookup (o : Ordinary r) (h : Reached r k root 0x2087e0)
    (proc : reg (stage r k) 14 = Roles.procAddr who) (ax : reg (stage r k) 0 = num fd.val)
    (ev : lo (stage r k) 3 = events)
    (live : LiveTables (r.state k).cpu.external) (links : PollLinks (r.state k).cpu.external) :
    ∃ l, PollOne r k l root (pollFd (r.state k).cpu.external who fd events) := by
  have bd := fdAddr_bounds who fd
  let x := memLoad (r.state k).cpu.external (fdAddr who fd) 16
  obtain ⟨a,fa⟩ := cmp32Imm8Step o h 0xf8 31 rfl rfl b2087e0
  have ok : cc (stage r (k+1)) 7 = false := by
    rw [cc,fa,cmpSpec_ja]
    change decide (31 < ((reg (stage r k) 0).setWidth 32).toNat) = false
    rw [ax]
    exact (by decide : ∀ f : Fin 32, decide (31 < ((num f.val).setWidth 32).toNat) = false) fd
  have b := cond8 o a.dest 7 0x15 false ok b2087e3 (by decide)
  have st2 := a.still.trans b.still
  have addr : (AddrMode.sib 14 (some 0) 2 (.d32 0x308)).addr (stage r (k+2)) 0x2087ee = fdAddr who fd := by
    change reg (stage r (k+2)) 14 + (reg (stage r (k+2)) 0 <<< 2) + 0x308 = _
    rw [b.regs,a.regs,proc,b.regs,a.regs,ax,fd_sib_addr]
  have c := movzwlRexStep o b.dest 0x41 (by decide) 0 (.sib 14 (some 0) 2 (.d32 0x308))
    (by decide) rfl rfl b2087e5 addr ((live.flow (P := fun _ => False) (.plain st2)).backed (by omega) (by omega))
  have v : reg (stage r (k+3)) 0 = x.setWidth 64 :=
    c.val.trans (by rw [stillMemLoadEq st2 _ _ (by omega)])
  have d : Changed r (k+3) root 0x2087f4 1 (((reg (stage r (k+3)) 0 + 0xffffffffffffff7f).setWidth 32).setWidth 64) :=
    lea32Step o c.dest 1 (.base 0 (.d32 0xffffff7f)) (by decide) rfl rfl b2087ee
  obtain ⟨e,fe⟩ := cmp16Imm8Step o d.dest 0xf9 0x80 rfl rfl b2087f4
  have valid : cc (stage r (k+5)) 3 = decide (1 ≤ x.toNat ∧ x.toNat ≤ 128) := by
    rw [cc,fe]
    change condHolds 3 (cmpSpec ((reg (stage r (k+4)) 1).setWidth 16) _) = _
    rw [d.val,v]; exact pollCheck x
  have f := cond8 o e.dest 3 4 _ valid b2087f8 (by decide)
  have pc := f.dest
  have st : Still r k (k+6) := ((st2.trans c.still).trans d.still).trans (e.still.trans f.still)
  have keep (j : BitVec 5) (ne : j ≠ 0) (ne' : j ≠ 1) : reg (stage r (k+6)) j = reg (stage r k) j := by
    rw [f.regs,e.regs,d.other j ne',c.other j ne,b.regs,a.regs]
  unfold pollFd
  dsimp only
  by_cases yes : 1 ≤ x.toNat ∧ x.toNat ≤ 128
  · rw [decide_eq_true yes] at pc
    have yok : 1 ≤ fdOfile (r.state k).cpu.external who fd ∧ fdOfile (r.state k).cpu.external who fd ≤ 128 := yes
    rw [dite_eq_left yok]
    let i : Fin 128 := ⟨x.toNat-1,by omega⟩
    have g : Changed r (k+6) root 0x208800 0 ((lo (stage r (k+6)) 0 - 1).setWidth 64) :=
      (dec32Step o pc 0xc8 rfl rfl b2087fe).1
    have j : Changed r (k+7) root 0x208804 0
        (reg (stage r (k+7)) 0 + (reg (stage r (k+7)) 0 <<< 1) + 0) :=
      lea64Step o g.dest 0x48 (by decide) 0 (.sib 0 (some 0) 1 .none) (by decide) rfl rfl b208800
    have t : Changed r (k+8) root 0x20880c 0 ((reg (stage r (k+8)) 0 <<< 3) + 0x211d60) :=
      lea64Step o j.dest 0x48 (by decide) 0 (.abs (some 0) 3 0x211d60) (by decide) rfl rfl b208804
    have ofile : reg (stage r (k+9)) 0 = ofileAddr i := by
      rw [t.val,j.val,g.val,lo,f.regs,e.regs,d.other 0 (by decide),v]
      exact pollFileAddress x yes
    have u := pollDl o t.dest b20880c
    have w := mov32Imm32Step o u.dest 0xb9 (by unfold MovImmOpcode; decide) 32 b20880e
    obtain ⟨y,z⟩ := test8SelfStep o w.dest 0xd2 rfl (by decide) (by decide) rfl b208813
    have nz : cc (stage r (k+12)) 4 = false := by
      rw [z]; change decide ((reg (stage r (k+11)) 2).setWidth 8 = 0) = false
      rw [w.other 2 (by decide),u.val,Refine.setWidth_mergeGPR (k := 8) (n := 8) _ _ (by decide) (by decide)]
      decide
    have end0 := cond32 o y.dest 4 0xffffff45 false nz b208815 (by decide)
    have fl : Flow r k (k+13) (StackPart (reg (stage r k) 4)) :=
      .plain ((st.trans ((g.still.trans j.still).trans t.still)).trans
        ((u.still.trans w.still).trans (y.still.trans end0.still)))
    have pres (j' : BitVec 5) (j0 : j' ≠ 0) (j1 : j' ≠ 1) (j2 : j' ≠ 2) :
        reg (stage r (k+13)) j' = reg (stage r k) j' := by
      rw [end0.regs,y.regs,w.other j' j1,u.other j' j2,t.other j' j0,j.other j' j0,g.other j' j0,keep j' j0 j1]
    have eq := PollTables.stack fl
    obtain ⟨l,result⟩ := pollOne_file o end0.dest (idx := i)
      (by rw [end0.regs,y.regs,w.other 0 (by decide),u.other 0 (by decide),ofile])
      (live.flow fl) (eq.links links) (events := events)
      (by rw [lo,pres 3 (by decide) (by decide) (by decide)]; exact ev)
    rw [eq.file] at result
    exact ⟨l,result.pre fl (fun j j0 j1 j2 _ => pres j j0 j1 j2)⟩
  · rw [decide_eq_false yes] at pc
    have bad : ¬ (1 ≤ fdOfile (r.state k).cpu.external who fd ∧ fdOfile (r.state k).cpu.external who fd ≤ 128) := yes
    rw [dite_eq_right bad]
    obtain ⟨dest,val,tail,pres⟩ := pollInvalid o pc
    refine ⟨_,dest,val,.plain (st.trans tail),?_⟩
    intro j j0 j1 j2 _
    rw [pres j j1 j2,keep j j0 j1]

def PollDeniedAt (m : Ram) (who : Fin 16) : Prop :=
  Roles.procAddr who ≠ 0x20d210 ∨ memLoad m (Roles.procAddr who + 0x2c0) 32 = 0

def pollValue (m : Ram) (who : Fin 16) (fd : BitVec 32) (ev : BitVec 16) : BitVec 32 :=
  if fd.msb then 0 else if fd = 0x400 then 32 else
    if inside : fd.toNat ≤ 31 then pollFd m who ⟨fd.toNat,by omega⟩ (ev.setWidth 32) else 32

theorem PollTables.value (eq : PollTables mem mem') (slot : Fin 16) (fd : BitVec 32) (ev : BitVec 16) :
    pollValue mem' slot fd ev = pollValue mem slot fd ev := by
  unfold pollValue
  split
  · rfl
  split
  · rfl
  split
  · exact eq.descriptor _ _ _
  · rfl

theorem pollOne (o : Ordinary r) (h : Reached r k root 0x20877c)
    (proc : reg (stage r k) 14 = Roles.procAddr who)
    (slot : Cell (r.state k).cpu.external (pollRecord (stage r k)))
    (live : LiveTables (r.state k).cpu.external) (links : PollLinks (r.state k).cpu.external)
    (deny : memLoad (r.state k).cpu.external (pollRecord (stage r k)) 32 = 0x400 →
      PollDeniedAt (r.state k).cpu.external who) :
    ∃ l, PollOne r k l root (pollValue (r.state k).cpu.external who
      (memLoad (r.state k).cpu.external (pollRecord (stage r k)) 32)
      (memLoad (r.state k).cpu.external (pollRecord (stage r k)+4) 16)) := by
  let x := memLoad (r.state k).cpu.external (pollRecord (stage r k)) 32
  let ev := memLoad (r.state k).cpu.external (pollRecord (stage r k)+4) 16
  change ∃ l, PollOne r k l root (pollValue (r.state k).cpu.external who x ev)
  unfold pollValue
  cases neg : x.msb with
  | true =>
    obtain ⟨dest,val,st,keep⟩ := pollOne_negative (fdBits := x) o h slot rfl neg
    exact ⟨_,dest,val,.plain st,fun j j0 j1 _ _ => keep j j0 j1⟩
  | false =>
    rw [ite_eq_right (by decide : false ≠ true)]
    by_cases net : x = 0x400
    · rw [ite_eq_left net]
      obtain ⟨l,_,step,_⟩ := pollOne_net_deny o h slot net (by rw [proc]; exact deny net) live
      exact ⟨l,step.dest,step.nval,.plain step.still,fun j j0 j1 _ j3 => step.keep j j0 j1 j3⟩
    rw [ite_eq_right net]
    by_cases inside : x.toNat ≤ 31
    · rw [dite_eq_left inside]
      let fd : Fin 32 := ⟨x.toNat,by omega⟩
      obtain ⟨loc,ax,bx,st,pres⟩ := pollOne_nonNetwork (fdBits := x) o h slot rfl neg net
      have fl : Flow r k (k+7) (StackPart (reg (stage r k) 4)) := .plain st
      have eq := PollTables.stack fl
      have value : reg (stage r (k+7)) 0 = num fd.val := by
        rw [ax]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth,num,BitVec.toNat_ofNat]
      obtain ⟨l,res⟩ := pollOne_lookup o loc ((pres 14 (by decide) (by decide) (by decide)).trans proc) value
        (events := ev.setWidth 32)
        (by rw [lo,bx,BitVec.setWidth_setWidth (by decide)]) (live.flow fl) (eq.links links)
      rw [eq.descriptor] at res
      exact ⟨l,res.pre fl (fun j j0 j1 _ j3 => pres j j0 j1 j3)⟩
    · rw [dite_eq_right inside]
      obtain ⟨dest,val,st,keep⟩ := pollOne_out_of_range o h slot rfl neg net (Nat.lt_of_not_ge inside)
      exact ⟨_,dest,val,.plain st,keep⟩

end JobChannel.HTTPS.Agent.Low
