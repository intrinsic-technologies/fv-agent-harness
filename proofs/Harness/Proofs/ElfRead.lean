import Harness.Proofs.ElfOps

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.ElfExec
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Sched (R D M field area Trail Slot)
open _root_.JobChannel.HTTPS.Agent.Low.Channel
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add)

variable {root ret sp p q a x w : Word} {r : KernelRun} {k l u n : Nat} {s : Slot}

open _root_.JobChannel.HTTPS.Agent.Low.Direct (virtualAt stackBelow)
open Transfer (userByte homeOf userAt)
open Startup.Window (Span Present)
variable {m m' : Ram} {src dst buf hub off info : Word} {i j t depth : Nat}
variable {A B : Nat → Prop} {P : Word → Prop}

variable {out : Nat → Word} {size pa : Word} {kind inode : BitVec 32}
  {file : Word → Nat → Option UInt8}

theorem backing (fl : Flow r k l P) (rd : Backed (M r k) a n)
    (hi : a.toNat+n ≤ 0x1600000) : Backed (M r l) a n := by
  refine ⟨rd.lo,rd.hi,fun j hj => fl.live _ (.inl ?_) (rd.live j hj)⟩
  rw [rd.addr hj]; omega

structure Source (m : Ram) (src : Word) (kind inode : BitVec 32) (pa size : Word) : Prop where
  top : src.toNat+24 ≤ 0x1600000
  kRead : Backed m src 4
  iRead : Backed m (src+4) 4
  pRead : Backed m (src+8) 8
  sRead : Backed m (src+16) 8
  tag : memLoad m src 32 = kind
  ino : memLoad m (src+4) 32 = inode
  base : memLoad m (src+8) 64 = pa
  len : memLoad m (src+16) 64 = size

theorem Source.move (h : Source (M r k) src kind inode pa size) (fl : Flow r k l (StackPart sp))
    (lo : sp.toNat ≤ src.toNat) : Source (M r l) src kind inode pa size := by
  have := h.top
  have p4 : (src+4).toNat = src.toNat+4 := small_add (i := 4) (by omega)
  have p8 : (src+8).toNat = src.toNat+8 := small_add (i := 8) (by omega)
  have p16 : (src+16).toNat = src.toNat+16 := small_add (i := 16) (by omega)
  have same (a : Word) (n : Nat) (h1 : sp.toNat ≤ a.toNat) (h2 : a.toNat+n/8 ≤ 0x1600000) :
      D r l a n = D r k a n :=
    flowMemLoadEq fl _ _ h2 fun i hi hit => by
      have := small_add (a := a) (i := i) (by omega)
      have := hit.2
      omega
  exact ⟨h.top,backing fl h.kRead (by omega),backing fl h.iRead (by omega),
    backing fl h.pRead (by omega),backing fl h.sRead (by omega),
    (same _ 32 lo (by omega)).trans h.tag,(same (src+4) 32 (by omega) (by omega)).trans h.ino,
    (same (src+8) 64 (by omega) (by omega)).trans h.base,
    (same (src+16) 64 (by omega) (by omega)).trans h.len⟩

def readWords (r : KernelRun) (k : Nat) (ret : Word) :=
  [R r k 0, R r k 3, R r k 5, ret]

theorem readEnter (o : Ordinary r) (h : Entering r k root 0x2061b0 ret (depth+3)) :
    Reached r (k+4) root 0x2061b6 ∧ Stack r (k+4) depth (readWords r k ret) ∧
    R r (k+4) 4 + 8 + 8 + 8 = R r k 4 ∧
    (R r (k+4) 4).toNat ≤ (R r k 4).toNat ∧
    Flow r k (k+4) (StackPart (R r k 4)) ∧
    ∀ j, j ≠ 4 → j ≠ 5 → reg (stage r (k+4)) j = reg (stage r k) j := by
  have a : Pushed r k root 0x2061b1 (R r k 4-8) (R r k 5) :=
    push o h.dest rfl h.stack.free.fst 0x55 (by unfold PushOpcode; decide) b2061b0
  have b : Changed r (k+1) root 0x2061b4 5 (reg (stage r (k+1)) 4) :=
    mov64RRStep o a.dest 0x48 0xe5 (by decide) rfl b2061b1
  have st := (h.stack.push a).still b.still (b.other 4 (by decide))
  have c : Pushed r (k+2) root 0x2061b5 (R r (k+2) 4-8) (R r (k+2) 3) :=
    push o b.dest rfl st.free.fst 0x53 (by unfold PushOpcode; decide) b2061b4
  have st' := st.push c
  have d : Pushed r (k+3) root 0x2061b6 (R r (k+3) 4-8) (R r (k+3) 0) :=
    push o c.dest rfl st'.free.fst 0x50 (by unfold PushOpcode; decide) b2061b5
  obtain ⟨fa,la⟩ := Transfer.pushAt a (Nat.le_refl _)
  have eq : R r (k+2) 4 = R r (k+1) 4 := b.other 4 (by decide)
  obtain ⟨fc,lc⟩ := Transfer.pushAt c (sp := R r k 4) (eq ▸ la : (R r (k+2) 4).toNat ≤ _)
  obtain ⟨fd,ld⟩ := Transfer.pushAt d lc
  refine ⟨d.dest,?_,?_,ld,((fa.trans (.plain b.still)).trans fc).trans fd,?_⟩
  · have z := st'.push d
    simp only [Sched.R] at z
    rw [c.regs 0 (by decide),b.other 0 (by decide),a.regs 0 (by decide),
      b.other 3 (by decide),a.regs 3 (by decide)] at z
    exact z
  · simp only [Sched.R]
    simp only [Sched.R] at a c d
    rw [d.ptr,BitVec.sub_add_cancel,c.ptr,BitVec.sub_add_cancel,b.other 4 (by decide),
      a.ptr,BitVec.sub_add_cancel]
  · intro j h4 h5
    rw [d.regs j h4,c.regs j h4,b.other j h5,a.regs j h4]

theorem readLeave {entry : Nat} (o : Ordinary r) (h : Reached r k root 0x206239)
    (st : Words (M r k) (reg (stage r k) 4) (readWords r entry ret))
    (pos : R r k 4 + 8 + 8 + 8 = sp) (low : ret.toNat < 2^32) :
    Reached r (k+4) root ret ∧ R r (k+4) 4 = sp+8 ∧ R r (k+4) 0 = R r k 0 ∧
    Still r k (k+4) ∧ R r (k+4) 3 = R r entry 3 ∧ R r (k+4) 5 = R r entry 5 ∧
    ∀ j, 12 ≤ j.toNat → j.toNat ≤ 15 → reg (stage r (k+4)) j = reg (stage r k) j := by
  have a : Changed r k root 0x20623d 4 (R r k 4+8) :=
    add64Imm8Step o h 0x48 0xc4 8 (by decide) rfl rfl b206239
  have b : Popped r (k+1) root 0x20623e (R r k 4+8) 3 (R r entry 3) :=
    pop o a.dest a.val (st.shift a.below).first 0x5b (by unfold PopOpcode; decide) (by decide) b20623d
  have w := (st.shift a.below).shift b.below
  have c : Popped r (k+2) root 0x20623f (R r k 4+8+8) 5 (R r entry 5) :=
    pop o b.dest b.ptr w.first 0x5d (by unfold PopOpcode; decide) (by decide) b20623e
  have d := leave o c.dest c.ptr (w.shift c.below).first low b20623f
  have keep (j : BitVec 5) (j3 : j ≠ 3) (j4 : j ≠ 4) (j5 : j ≠ 5) :
      R r (k+4) j = R r k j :=
    (d.other j j4).trans ((c.regs j j5 j4).trans ((b.regs j j3 j4).trans (a.other j j4)))
  refine ⟨d.dest,d.val.trans (congrArg (·+8) pos),keep 0 (by decide) (by decide) (by decide),
    (a.still.trans b.still).trans (c.still.trans d.still),
    (d.other 3 (by decide)).trans ((c.regs 3 (by decide) (by decide)).trans b.val),
    (d.other 5 (by decide)).trans c.val,?_⟩
  intro j lo _
  exact keep j (by rintro rfl; contradiction) (by rintro rfl; contradiction) (by rintro rfl; contradiction)

theorem subtractOffset (o : Ordinary r) (h : Reached r k root 0x2061bf) :
    Changed r k root 0x2061c2 0 (reg (stage r k) 0 - reg (stage r k) 6) ∧
    cc (stage r (k+1)) 2 = decide ((reg (stage r k) 0).toNat < (reg (stage r k) 6).toNat) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2061c2
    (sub_r64_r64_effect_step 0x2061bf 0x48 0xf0 (by decide) rfl)
    (sub_r64_r64_effect_exact 0x2061bf 0x48 0xf0 (by decide) rfl) h.pc b2061bf rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.flags.1

theorem lowMerge (v : BitVec 8) (x : Word) : (mergeGPR 8 v x).setWidth 8 = v := by
  have h := X86Proofs.Refine.setWidth_mergeGPR (k := 8) (n := 8) v x (by decide) (by decide)
  rwa [BitVec.setWidth_eq] at h

def badRead (size off len : Word) :=
  (if (size-off).toNat < len.toNat then 1#8 else 0#8) |||
  (if size.toNat < off.toNat then 1#8 else 0#8)

theorem badRead_eq (size off len : Word) :
    badRead size off len = 0 ↔ off.toNat + len.toNat ≤ size.toNat := by
  unfold badRead
  rw [BitVec.toNat_sub]
  split <;> split <;> constructor <;> intro z <;> first | contradiction | rfl | omega

theorem readBounds (o : Ordinary r) (h : Reached r k root 0x2061bb)
    (di : reg (stage r k) 7 = src) (si : reg (stage r k) 6 = off)
    (cx : reg (stage r k) 1 = w) (dataS : Source (M r k) src kind inode pa size) :
    Transfer.Block r k 7 root 0x2061d3 [0,8,9] ∧
    (reg (stage r (k+7)) 8).setWidth 8 = badRead size off w ∧
    cc (stage r (k+7)) 4 = decide (kind = 0) := by
  have a : Changed r k root 0x2061bf 0 (memLoad (M r k) (src+16) 64) :=
    Dispatch.load64Step o h 0x48 (by decide) 0 (.base 7 (.d8 16)) (by decide) rfl rfl b2061bb
      (by change reg (stage r k) 7 + 16 = _; rw [di]) dataS.sRead
  obtain ⟨b,cf⟩ := subtractOffset o a.dest
  have c : Changed r (k+2) root 0x2061c6 9
      (mergeGPR 8 (if cc (stage r (k+2)) 2 then 1 else 0) (reg (stage r (k+2)) 9)) :=
    setccRexStep o b.dest 2 0x41 0xc1 (by decide) rfl _ rfl b2061c2
  obtain ⟨d,cmp⟩ := cmp64RRStep o c.dest 0x48 0xc8 (by decide) rfl b2061c6
  have e := Transfer.carryByte o d.dest b2061c9
  have f : Changed r (k+5) root 0x2061d0 8 (mergeGPR 8
      ((reg (stage r (k+5)) 8).setWidth 8 ||| (reg (stage r (k+5)) 9).setWidth 8)
      (reg (stage r (k+5)) 8)) :=
    or8RRRexStep o e.dest 0x45 0xc8 (by decide) rfl b2061cd
  have st := ((a.still.trans b.still).trans (c.still.trans d.still)).trans (e.still.trans f.still)
  have keep (j : BitVec 5) (ne : j ∉ [0,8,9]) : reg (stage r (k+6)) j = reg (stage r k) j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [f.other j ne.2.1,e.other j ne.2.1,d.regs,c.other j ne.2.2,b.other j ne.1,a.other j ne.1]
  have here := dataS.move (Flow.plain (P := StackPart src) st) (Nat.le_refl _)
  obtain ⟨g,tag⟩ := cmpMem32LowStep o f.dest (.base 7 .none) (by decide) rfl rfl 0 b2061d0
    (a := src) (by change reg (stage r (k+6)) 7 + 0#64 = _; rw [BitVec.add_zero,keep 7 (by decide),di]) here.kRead
  have lt : cc (stage r (k+4)) 2 =
      decide ((reg (stage r (k+3)) 0).toNat < (reg (stage r (k+3)) 1).toNat) := by
    rw [cc,cmp]; rfl
  refine ⟨⟨st.trans g.still,g.dest,fun j ne => (g.regs j).trans (keep j ne)⟩,?_,?_⟩
  · rw [g.regs,f.val,lowMerge,e.val,lowMerge,e.other 9 (by decide),d.regs,c.val,lowMerge,
      lt,cf,c.other 0 (by decide),b.val,a.val,dataS.len,a.other 6 (by decide),si,
      c.other 1 (by decide),b.other 1 (by decide),a.other 1 (by decide),cx]
    simp only [badRead,decide_eq_true_eq]
    rfl
  · rw [cc,tag,here.tag,condHolds_4,cmpSpec_ZF,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
    rfl

def readPc (kind : BitVec 32) (ok : Bool) : Word :=
  if ok then (if kind = 0 then 0x20620a else 0x2061e1) else 0x206239

theorem readSelect (o : Ordinary r) (h : Reached r k root 0x2061d3)
    (tag : cc (stage r k) 4 = decide (kind = 0))
    (ok : Bool) (flag : decide ((reg (stage r k) 8).setWidth 8 = 0) = ok) :
    Transfer.Block r k 4 root (readPc kind ok) [0] ∧ R r (k+4) 0 = noexec := by
  by_cases z : kind = 0
  · rw [decide_eq_true z] at tag
    have a : Retained r k root 0x2061fe := cond8 o h 4 0x29 _ tag b2061d3 (by decide)
    have b : Changed r (k+1) root 0x206205 0 noexec :=
      Trap.mov64Imm32Step o a.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff8 b2061fe
    obtain ⟨c,zf⟩ := Transfer.testCarry o b.dest b206205
    have jnz : cc (stage r (k+3)) 5 = !ok := by
      rw [cc,condHolds_5,←condHolds_4,←cc,zf,b.other 8 (by decide),a.regs,flag]
    have d : Retained r (k+3) root (readPc kind ok) := by
      have step := cond8 o c.dest 5 0x2f _ jnz b206208 (by decide)
      unfold readPc
      rw [ite_eq_left z]
      cases ok <;> exact step
    refine ⟨⟨(a.still.trans b.still).trans (c.still.trans d.still),d.dest,?_⟩,
      (d.regs 0).trans ((c.regs 0).trans b.val)⟩
    intro j ne
    rw [d.regs,c.regs,b.other j (by simpa using ne),a.regs]
  · rw [decide_eq_false z] at tag
    have a : Retained r k root 0x2061d5 := cond8 o h 4 0x29 _ tag b2061d3 (by decide)
    have b : Changed r (k+1) root 0x2061dc 0 noexec :=
      Trap.mov64Imm32Step o a.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff8 b2061d5
    obtain ⟨c,zf⟩ := Transfer.testCarry o b.dest b2061dc
    have jnz : cc (stage r (k+3)) 5 = !ok := by
      rw [cc,condHolds_5,←condHolds_4,←cc,zf,b.other 8 (by decide),a.regs,flag]
    have d : Retained r (k+3) root (readPc kind ok) := by
      have step := cond8 o c.dest 5 0x58 _ jnz b2061df (by decide)
      unfold readPc
      rw [ite_eq_right z]
      cases ok <;> exact step
    refine ⟨⟨(a.still.trans b.still).trans (c.still.trans d.still),d.dest,?_⟩,
      (d.regs 0).trans ((c.regs 0).trans b.val)⟩
    intro j ne
    rw [d.regs,c.regs,b.other j (by simpa using ne),a.regs]

theorem baseAdd (o : Ordinary r) (h : Reached r k root 0x20620a)
    (di : reg (stage r k) 7 = src) (rd : Backed (M r k) (src+8) 8) :
    Changed r k root 0x20620e 6 (reg (stage r k) 6 + D r k (src+8) 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  subst src
  have b := rd.busData
  obtain ⟨t,step,e⟩ := plain h 0x20620e
    (add_r64_m64_effect_step_data 0x20620a 0x48 (by decide) 6 (.base 7 (.d8 8)) (by decide) rfl rfl)
    (add_r64_m64_effect_exact_data 0x20620a 0x48 (by decide) 6 (.base 7 (.d8 8)) (by decide) rfl rfl)
    ⟨h.pc,b.limit,b⟩ b20620a rfl rfl
  have v : reg t 6 = reg (stage r k) 6 +
      memLoad (stage r k).external (reg (stage r k) 7 + 8) 64 := e.writes
  rw [Backed.load (n := 64) b,stage_ram] at v
  exact Fetched.change step o v fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem kvaSelect (x : Word) :
    (if x >>> 32 = 0 then x else (0xffff800000000000 : Word) + x) = virtualAt x := by
  have iff : x >>> 32 = 0 ↔ x.toNat < 2^32 := by
    rw [←BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change _ = 0 ↔ _
    omega
  simp only [iff,virtualAt]
  split
  · rfl
  · exact BitVec.add_comm _ _

theorem memoryArgs (o : Ordinary r) (h : Reached r k root 0x20620a)
    (di : reg (stage r k) 7 = src) (si : reg (stage r k) 6 = off)
    (dx : reg (stage r k) 2 = dst) (cx : reg (stage r k) 1 = w)
    (dataS : Source (M r k) src kind inode pa size) :
    Transfer.Block r k 10 root 0x206232 [0,2,6,7] ∧
    reg (stage r (k+10)) 7 = dst ∧ reg (stage r (k+10)) 6 = virtualAt (off+pa) ∧
    reg (stage r (k+10)) 2 = w := by
  have a := baseAdd o h di dataS.pRead
  have av : reg (stage r (k+1)) 6 = off+pa := by rw [a.val,si]; exact congrArg (off+·) dataS.base
  have b : Changed r (k+1) root 0x206211 7 (reg (stage r (k+1)) 6) :=
    mov64RRStep o a.dest 0x48 0xf7 (by decide) rfl b20620e
  have c : Changed r (k+2) root 0x206215 7 (reg (stage r (k+2)) 7 >>> 32) :=
    (Trap.shr64Imm8Step o b.dest 0x48 0xef 32 (by decide) rfl rfl b206211).1
  have d : Changed r (k+3) root 0x20621f 0 0xffff800000000000 :=
    Dispatch.mov64Imm64Step o c.dest 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide)
      0xffff800000000000 b206215
  have e := Transfer.op5aa3 o d.dest b20621f
  obtain ⟨f,zf,_⟩ := test64SelfStep o e.dest 0x48 0xff (by decide) rfl rfl b206222
  have z : cc (stage r (k+6)) 4 = decide ((off+pa) >>> 32 = 0) := by
    change cc (stage r (k+6)) 4 = decide (reg (stage r (k+5)) 7 = 0) at zf
    rw [zf,e.other 7 (by decide),d.other 7 (by decide),c.val,b.val,av]
  have g : Changed r (k+6) root 0x206229 0 (if cc (stage r (k+6)) 4 then
        reg (stage r (k+6)) 6 else reg (stage r (k+6)) 0) := by
    letI := binding r (k+6)
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,step,ef⟩ := plain f.dest 0x206229
      (cmov_r64_r64_effect_step 0x206225 4 0x48 (by decide) 0xc6 rfl (cc (stage r (k+6)) 4))
      (cmov_r64_r64_effect_exact 0x206225 4 0x48 (by decide) 0xc6 rfl (cc (stage r (k+6)) 4))
      ⟨f.dest.pc,rfl⟩ b206225 rfl rfl
    exact Fetched.change step o ef.writes fun j ne =>
      ef.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  have v : reg (stage r (k+7)) 0 = virtualAt (off+pa) := by
    rw [g.val,z,f.regs,f.regs,e.val,e.other 6 (by decide),d.val,d.other 6 (by decide),
      c.other 6 (by decide),b.other 6 (by decide),av]
    simp only [decide_eq_true_eq,kvaSelect]
  have m1 : Changed r (k+7) root 0x20622c 7 (reg (stage r (k+7)) 2) :=
    mov64RRStep o g.dest 0x48 0xd7 (by decide) rfl b206229
  have m2 : Changed r (k+8) root 0x20622f 6 (reg (stage r (k+8)) 0) :=
    mov64RRStep o m1.dest 0x48 0xc6 (by decide) rfl b20622c
  have m3 := Transfer.op5a92 o m2.dest b20622f
  have kept (j : BitVec 5) (j0 : j ≠ 0) (j6 : j ≠ 6) (j7 : j ≠ 7) :
      reg (stage r (k+7)) j = reg (stage r k) j := by
    rw [g.other j j0,f.regs,e.other j j0,d.other j j0,c.other j j7,b.other j j7,a.other j j6]
  refine ⟨⟨(((a.still.trans b.still).trans (c.still.trans d.still)).trans
    ((e.still.trans f.still).trans g.still)).trans ((m1.still.trans m2.still).trans m3.still),m3.dest,?_⟩,?_,?_,?_⟩
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [m3.other j ne.2.1,m2.other j ne.2.2.1,m1.other j ne.2.2.2,kept j ne.1 ne.2.2.1 ne.2.2.2]
  · rw [m3.other 7 (by decide),m2.other 7 (by decide),m1.val,kept 2 (by decide) (by decide) (by decide),dx]
  · rw [m3.other 6 (by decide),m2.val,m1.other 0 (by decide),v]
  · rw [m3.val,m2.other 1 (by decide),m1.other 1 (by decide),kept 1 (by decide) (by decide) (by decide),cx]

theorem afterFile (o : Ordinary r) (h : Reached r k root 0x2061ec) :
    Transfer.Block r k 5 root 0x206239 [0,1] ∧
    reg (stage r (k+5)) 0 = if reg (stage r k) 0 = reg (stage r k) 3 then 0 else noexec := by
  have a : Changed r k root 0x2061ee 1 0 := xor32SelfStep o h 0xc9 rfl rfl b2061ec
  obtain ⟨b,cmp⟩ := cmp64RRStep o a.dest 0x48 0xd8 (by decide) rfl b2061ee
  have cf : cc (stage r (k+2)) 4 = decide (reg (stage r k) 0 = reg (stage r k) 3) := by
    change flags (stage r (k+2)) = cmpSpec (reg (stage r (k+1)) 0) (reg (stage r (k+1)) 3) at cmp
    rw [cc,cmp,condHolds_4,cmpSpec_ZF,a.other 0 (by decide),a.other 3 (by decide),
      Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  have c : Changed r (k+2) root 0x2061f4 1 (mergeGPR 8
      (if cc (stage r (k+2)) 4 then 1 else 0) (reg (stage r (k+2)) 1)) :=
    setccStep o b.dest 4 0xc1 rfl (by decide) _ rfl b2061f1
  have d : Changed r (k+3) root 0x2061fc 0 ((reg (stage r (k+3)) 1 <<< 3) + 0xfffffffffffffff8) :=
    lea64Step o c.dest 0x48 (by decide) 0 (.abs (some 1) 3 0xfffffff8) (by decide) rfl rfl b2061f4
  have e := jump8 o d.dest 0x3b b2061fc (by decide)
  refine ⟨⟨(a.still.trans b.still).trans ((c.still.trans d.still).trans e.still),e.dest,?_⟩,?_⟩
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [e.regs,d.other j ne.1,c.other j ne.2,b.regs,a.other j ne.2]
  · rw [e.regs,d.val,c.val,cf,b.regs,a.val]
    simp only [decide_eq_true_eq]
    split <;> rfl

variable {bytes : Nat → Option UInt8}

structure ReadBody (r : KernelRun) (k l : Nat) (root : Word) (out : Nat → Word)
    (n : Nat) (bytes : Nat → Option UInt8) : Prop where
  dest : Reached r l root 0x206239
  ptr : reg (stage r l) 4 = reg (stage r k) 4
  keep : ∀ j : BitVec 5, 12 ≤ j.toNat → j.toNat ≤ 15 → reg (stage r l) j = reg (stage r k) j
  fl : Flow r k l (ramReadMask (R r k 4) out n)
  answer : R r l 0 = noexec ∨ (R r l 0 = 0 ∧ ∀ i < n, (M r l)[out i]? = bytes i)

theorem ReadBody.before {kill : List (BitVec 5)} (h : ReadBody r (k+t) l root out n bytes)
    (b : Transfer.Block r k t root p kill)
    (ptr : (4 : BitVec 5) ∉ kill)
    (keep : ∀ j : BitVec 5, 12 ≤ j.toNat → j.toNat ≤ 15 → j ∉ kill) :
    ReadBody r k l root out n bytes := by
  refine ⟨h.dest,h.ptr.trans (b.kept _ ptr),
    fun j lo hi => (h.keep j lo hi).trans (b.kept _ (keep j lo hi)),?_,h.answer⟩
  have f := h.fl
  unfold Sched.R at f
  rw [b.kept _ ptr] at f
  exact (Flow.plain b.still).trans f

theorem readFromMemory (o : Ordinary r) (h : Reached r k root 0x20620a)
    (di : reg (stage r k) 7 = src) (si : reg (stage r k) 6 = off)
    (dx : reg (stage r k) 2 = virtualAt (out 0)) (cx : reg (stage r k) 1 = num n)
    (dataS : Source (M r k) src kind inode pa size)
    (room : Space (M r k) (R r k 4) 2)
    (map : Direct.Mapped r k root)
    (pos : 0 < n) (cap : n ≤ 4096)
    (batch : Batch (M r k) (localByte (off+pa)) out n)
    (eq : ∀ i < n, (M r k)[localByte (off+pa) i]? = bytes i) :
    ∃ l, ReadBody r k l root out n bytes := by
  obtain ⟨b,di',si',dx'⟩ := memoryArgs o h di si dx cx dataS
  have sp := b.kept 4 (by decide)
  have space := flowSpace (Flow.plain (P := fun _ => False) b.still) room
  have c : Pushed r (k+10) root 0x206e60 (R r k 4-8) 0x206237 :=
    call o b.dest (by rw [sp]) space.fst 0xc29 b206232 (by decide)
  have bd := stackBelow room.fst
  have front : Flow r k (k+11) (StackPart (R r k 4)) :=
    (Flow.plain b.still).trans (Flow.push c (Nat.le_of_eq bd))
  have local0 : localByte (off+pa) 0 = off+pa := BitVec.add_zero _
  obtain ⟨back,ptr,regs,mv⟩ := memcpyAny o c.dest (map.keep (c.high.trans b.still.high))
    (c.keep space.rest.fst) c.ptr ⟨c.keep c.entry,c.top⟩ (by decide) (batch.grow front)
    ((c.regs 7 (by decide)).trans di') (by rw [c.regs 6 (by decide),si',local0])
    ((c.regs 2 (by decide)).trans dx') pos cap
  have z : Changed r _ root 0x206239 0 0 := xor32SelfStep o back 0xc0 rfl rfl b206237
  refine ⟨_,z.dest,?_,?_,?_,.inr ⟨z.val,?_⟩⟩
  · exact (z.other 4 (by decide)).trans (ptr.trans (BitVec.sub_add_cancel _ _))
  · intro j lo hi
    have ok : ∀ j : BitVec 5, 12 ≤ j.toNat → j.toNat ≤ 15 →
        j ≠ 0 ∧ j ≠ 4 ∧ j ∉ Direct.copyClobbers ∧ j ∉ [0,2,6,7] := by decide
    obtain ⟨j0,j4,ne,nb⟩ := ok j lo hi
    exact (z.other j j0).trans ((regs j ne).trans ((c.regs j j4).trans (b.kept j nb)))
  · refine ((front.allow fun _ => Or.inl).trans (mv.flow.allow ?_)).trans (.plain z.still)
    exact fun _ h => h.imp_left fun hit => ⟨hit.1,by have := hit.2; omega⟩
  · intro i hi
    have a := batch.source.place i hi
    have fl : Flow r _ _ (fun _ => False) := .plain z.still
    exact (fl.frame _ (batch.target.place i hi).protectedByte id).trans
      ((mv.copied i hi).trans ((front.frame _ a.protectedByte
        (fun hit => a.away hit.1 (by have := hit.2; have := room.fst.hi; omega))).trans (eq i hi)))

theorem readFromFile (o : Ordinary r) (cb : RamfsReadCb r root depth file)
    (h : Reached r k root 0x2061e1)
    (di : reg (stage r k) 7 = src) (si : reg (stage r k) 6 = off)
    (dx : reg (stage r k) 2 = virtualAt (out 0)) (cx : reg (stage r k) 1 = num n)
    (dataS : Source (M r k) src kind inode pa size)
    (room : Space (M r k) (R r k 4) (depth+1))
    (pos : 0 < n) (cap : n ≤ 4096)
    (target : Range (M r k) out n) (inj : ∀ j < n, ∀ b < n, out j = out b → j = b)
    (eq : ∀ i < n, file (inode.setWidth 64) (off.toNat+i) = bytes i) :
    ∃ l, ReadBody r k l root out n bytes := by
  have a : Changed r k root 0x2061e4 7 ((memLoad (M r k) (src+4) 32).setWidth 64) := by
    rw [← num_word_eq_memLoad32]
    exact Dispatch.load32LowStep o h 7 (.base 7 (.d8 4)) (by decide) rfl rfl b2061e1
      (by change reg (stage r k) 7 + 4 = _; rw [di]) dataS.iRead
  have b : Changed r (k+1) root 0x2061e7 3 (reg (stage r (k+1)) 1) :=
    mov64RRStep o a.dest 0x48 0xcb (by decide) rfl b2061e4
  have st := a.still.trans b.still
  have c : Pushed r (k+2) root 0x203380 (R r k 4-8) 0x2061ec :=
    call o b.dest (by rw [b.other 4 (by decide),a.other 4 (by decide)])
      (room.fst.transport st.frame) 0xffffd194 b2061e7 (by decide)
  have bd := stackBelow room.fst
  have front : Flow r k (k+3) (StackPart (R r k 4)) :=
    (Flow.plain st).trans (Flow.push c (Nat.le_of_eq bd))
  have args : AtCall r (k+3) root 0x203380 0x2061ec (R r k 4-8)
      (inode.setWidth 64) off (virtualAt (out 0)) (num n) := by
    refine ⟨c.dest,c.ptr,c.keep c.entry,c.top,?_,?_,?_,?_⟩
    · rw [c.regs 7 (by decide),b.other 7 (by decide),a.val,dataS.ino]
    · rw [c.regs 6 (by decide),b.other 6 (by decide),a.other 6 (by decide),si]
    · rw [c.regs 2 (by decide),b.other 2 (by decide),a.other 2 (by decide),dx]
    · rw [c.regs 1 (by decide),b.other 1 (by decide),a.other 1 (by decide),cx]
  obtain ⟨l,v,res,copied⟩ := cb.run args (by decide) (flowSpace front room.rest) pos cap (target.grow front) inj
  obtain ⟨back,ans⟩ := afterFile o res.dest
  rw [res.rax,res.callee 3 (by decide) (by decide),c.regs 3 (by decide),b.val,a.other 1 (by decide),cx] at ans
  refine ⟨_,back.dest,?_,?_,?_,?_⟩
  · exact (back.kept 4 (by decide)).trans (res.rsp.trans (BitVec.sub_add_cancel _ _))
  · intro j lo hi
    have ok : ∀ j : BitVec 5, 12 ≤ j.toNat → j.toNat ≤ 15 →
        j ∉ [0,1] ∧ j ≠ 4 ∧ j ≠ 3 ∧ j ≠ 7 := by decide
    obtain ⟨ne,j4,j3,j7⟩ := ok j lo hi
    exact (back.kept j ne).trans ((res.callee j (.inr (.inr (.inr ⟨lo,hi⟩))) j4).trans
      ((c.regs j j4).trans ((b.other j j3).trans (a.other j j7))))
  · refine ((front.allow fun _ => Or.inl).trans (res.flow.allow ?_)).trans (.plain back.still)
    exact fun _ hit => Or.imp_left (fun h => ⟨h.1,by have := h.2; omega⟩) hit
  · by_cases full : v = num n
    · refine .inr ⟨ans.trans (ite_eq_left full),fun i hi => ?_⟩
      have fl : Flow r l (l+5) (fun _ => False) := .plain back.still
      exact (fl.frame _ (target.place i hi).protectedByte id).trans ((copied full i hi).trans (eq i hi))
    · exact .inl (ans.trans (ite_eq_right full))

structure ReadData (m : Ram) (src off : Word) (out : Nat → Word) (n : Nat)
    (file : Word → Nat → Option UInt8) (bytes : Nat → Option UInt8)
    (kind inode : BitVec 32) (pa size : Word) : Prop where
  source : Source m src kind inode pa size
  target : Range m out n
  inj : ∀ i < n, ∀ j < n, out i = out j → i = j
  fromMem : kind = 0 → off.toNat+n ≤ size.toNat →
    Batch m (localByte (off+pa)) out n ∧
    ∀ i < n, m[localByte (off+pa) i]? = bytes i
  fromFile : kind ≠ 0 → ∀ i < n, file (inode.setWidth 64) (off.toNat+i) = bytes i

theorem ReadData.move (h : ReadData (M r k) src off out n file bytes kind inode pa size)
    (fl : Flow r k l (StackPart sp)) (lo : sp.toNat ≤ src.toNat) :
    ReadData (M r l) src off out n file bytes kind inode pa size := by
  refine ⟨h.source.move fl lo,h.target.grow fl,h.inj,?_,h.fromFile⟩
  intro z ok
  obtain ⟨b,eq⟩ := h.fromMem z ok
  refine ⟨b.grow fl,fun i hi => ?_⟩
  have a := b.source.place i hi
  exact (fl.frame _ a.protectedByte (fun hit => a.away hit.1
    (by have := hit.2; have := h.source.top; omega))).trans (eq i hi)

theorem readCore (o : Ordinary r) (cb : RamfsReadCb r root depth file)
    (h : Reached r k root 0x2061b6) (map : Direct.Mapped r k root)
    (di : reg (stage r k) 7 = src) (si : reg (stage r k) 6 = off)
    (dx : reg (stage r k) 2 = virtualAt (out 0)) (cx : reg (stage r k) 1 = num n)
    (dataS : ReadData (M r k) src off out n file bytes kind inode pa size)
    (room : Space (M r k) (R r k 4) (depth+2)) (cap : n ≤ 4096) :
    ∃ l, ReadBody r k l root out n bytes := by
  obtain ⟨a,z,_⟩ := test64SelfStep o h 0x48 0xc9 (by decide) rfl rfl b2061b6
  change cc (stage r (k+1)) 4 = decide (reg (stage r k) 1 = 0) at z
  rw [cx] at z
  by_cases zero : n = 0
  · subst n
    have b : Retained r (k+1) root 0x206237 := cond8 o a.dest 4 0x7c true z b2061b9 (by decide)
    have c : Changed r (k+2) root 0x206239 0 0 := xor32SelfStep o b.dest 0xc0 rfl rfl b206237
    refine ⟨_,c.dest,?_,?_,.plain ((a.still.trans b.still).trans c.still),.inr ⟨c.val,by intros; omega⟩⟩
    · rw [c.other 4 (by decide),b.regs,a.regs]
    · intro j lo _
      rw [c.other j (by rintro rfl; contradiction),b.regs,a.regs]
  have len := num_small (i := n) (by omega)
  rw [decide_eq_false (by intro e; rw [e] at len; exact zero len.symm)] at z
  have b : Retained r (k+1) root 0x2061bb := cond8 o a.dest 4 0x7c false z b2061b9 (by decide)
  have start := a.still.trans b.still
  have reg0 (j) := (b.regs j).trans (a.regs j)
  have ds := dataS.move (Flow.plain (P := StackPart src) start) (Nat.le_refl _)
  obtain ⟨c,v,tag⟩ := readBounds o b.dest ((reg0 7).trans di) ((reg0 6).trans si)
    ((reg0 1).trans cx) ds.source
  obtain ⟨d,ax⟩ := readSelect o c.dest tag (decide (off.toNat+n ≤ size.toNat)) (by
    rw [v,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,badRead_eq,len])
  have block : Transfer.Block r k 13 root (readPc kind (decide (off.toNat+n ≤ size.toNat)))
      [0,8,9] := by
    refine ⟨(start.trans c.still).trans d.still,d.dest,?_⟩
    intro j ne
    have j0 : j ≠ 0 := fun e => ne (by rw [e]; decide)
    exact (d.kept j (by simpa using j0)).trans ((c.kept j ne).trans (reg0 j))
  have dest := block.dest
  simp only [readPc,decide_eq_true_eq] at dest
  by_cases ok : off.toNat+n ≤ size.toNat
  · rw [ite_eq_left ok] at dest
    have ds' := dataS.move (Flow.plain (P := StackPart src) block.still) (Nat.le_refl _)
    have space : Space (M r (k+13)) (R r (k+13) 4) (depth+2) := by
      unfold Sched.R
      rw [block.kept 4 (by decide)]
      exact flowSpace (Flow.plain (P := fun _ => False) block.still) room
    have run : ∃ l, ReadBody r (k+13) l root out n bytes := by
      have di' := (block.kept 7 (by decide)).trans di
      have si' := (block.kept 6 (by decide)).trans si
      have dx' := (block.kept 2 (by decide)).trans dx
      have cx' := (block.kept 1 (by decide)).trans cx
      by_cases mem : kind = 0
      · rw [ite_eq_left mem] at dest
        obtain ⟨batch,eq⟩ := ds'.fromMem mem ok
        exact readFromMemory o dest di' si' dx' cx' ds'.source (space.limit (by omega))
          (map.keep block.still.high) (by omega) cap batch eq
      · rw [ite_eq_right mem] at dest
        exact readFromFile o cb dest di' si' dx' cx' ds'.source (space.limit (by omega))
          (by omega) cap ds'.target ds'.inj (ds'.fromFile mem)
    obtain ⟨l,result⟩ := run
    exact ⟨l,result.before block (by decide) (by decide)⟩
  · rw [ite_eq_right ok] at dest
    exact ⟨_,dest,block.kept 4 (by decide),fun j lo hi => block.kept j
      ((by decide : ∀ j : BitVec 5, 12 ≤ j.toNat → j.toNat ≤ 15 → j ∉ [0,8,9]) j lo hi),
      .plain block.still,.inl ax⟩

theorem elf_read (o : Ordinary r) (cb : RamfsReadCb r root depth file)
    (a : AtCall r k root 0x2061b0 ret sp src off (virtualAt (out 0)) (num n))
    (low : ret.toNat < 2^32) (map : Direct.Mapped r k root)
    (room : Space (M r k) sp (depth+5)) (above : sp.toNat ≤ src.toNat)
    (dataS : ReadData (M r k) src off out n file bytes kind inode pa size)
    (cap : n ≤ 4096) :
    ∃ l v, SyscallResult r k l root ret sp v (ramReadMask sp out n) ∧
      (v = noexec ∨ (v = 0 ∧ ∀ i < n, (M r l)[out i]? = bytes i)) := by
  have entry : Entering r k root 0x2061b0 ret (depth+5) :=
    ⟨a.dest,.start (by rw [a.ptr]; exact room) (by rw [a.ptr]; exact ⟨a.cell,a.top⟩),low⟩
  obtain ⟨d,st,pos,le,fl,regs⟩ := readEnter (depth := depth+2) o entry
  unfold Sched.R at pos le fl
  rw [a.ptr] at pos le fl
  have map' := fl.mapped map (by
    intro x hx hit
    have lo : 0x1a00000 ≤ x.toNat := hx.1
    have := a.cell.hi; have := hit.2; omega)
  obtain ⟨l,res⟩ := readCore o cb d map' ((regs 7 (by decide) (by decide)).trans a.process)
    ((regs 6 (by decide) (by decide)).trans a.toPtr)
    ((regs 2 (by decide) (by decide)).trans a.fromPtr)
    ((regs 1 (by decide) (by decide)).trans a.count) (dataS.move fl above) st.free cap
  have keep : Pipes.Above (M r l) (M r (k+4)) (R r (k+4) 4) := by
    intro x ge hi
    apply res.fl.frame _ (.inl hi)
    rintro (hit|⟨i,lt,rfl⟩)
    · exact Nat.not_lt_of_ge ge hit.2
    · exact (dataS.target.place i lt).away (Nat.le_trans st.words.first.lo ge) hi
  have stack := st.words.above keep
  rw [←res.ptr] at stack pos
  obtain ⟨back,ptr,ax,after,bx,bp,high⟩ := readLeave o res.dest stack pos low
  refine ⟨_,R r l 0,⟨back,ptr,ax,?_,?_⟩,?_⟩
  · intro j hc nj
    rcases hc with rfl|rfl|rfl|⟨lo,hi⟩
    · exact bx
    · contradiction
    · exact bp
    · exact (high j lo hi).trans ((res.keep j lo hi).trans
        (regs j nj (by rintro rfl; contradiction)))
  · refine ((fl.allow fun _ => Or.inl).trans (res.fl.allow ?_)).trans (.plain after)
    exact fun _ hit => Or.imp_left (fun h => ⟨h.1,Nat.lt_of_lt_of_le h.2 le⟩) hit
  · rcases res.answer with err|⟨ok,copied⟩
    · exact .inl err
    · have last := Flow.plain (P := fun _ => False) after
      exact .inr ⟨ok,fun i hi => (last.frame _ (dataS.target.place i hi).protectedByte id).trans (copied i hi)⟩

end JobChannel.HTTPS.Agent.Low.ElfExec
