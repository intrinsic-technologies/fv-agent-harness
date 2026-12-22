import Harness.Proofs.VmChecks
import Harness.Proofs.TransferTableOps
import Harness.Proofs.PickNextBase
import X86Proofs.Instructions.Sub.Generated.RR.Triple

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
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

private theorem writeFs (o : Ordinary r) (h : Here r k root 0x2013b9)
    (addr : R r k 7 + 0x2e0 = a) (ok : loc a 8) :
    Write r k root 0x2013c0 a (R r k 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.base 7 (.d32 0x2e0))
  have eq : am.addr (stage r k) 0x2013c0 = a := addr
  have wr := h.bank.wr ok
  rw [←eq] at wr
  have out : ∃ t, Store root (stage r k) t 0x2013c0 a (R r k 2) := by
    rw [←eq]
    exact store h.dest 0x2013c0 (R r k 2) wr
      (mov_m64_r64_effect_step_data 0x2013b9 0x48 (by decide) 2 am (by decide) rfl rfl)
      (mov_m64_r64_effect_exact_data 0x2013b9 0x48 (by decide) 2 am (by decide) rfl rfl)
      ⟨h.dest.pc,wr.valid root⟩ (by unfold am; exact bytes2013b9) (by exact Lift.applyWrites_mem_external _ _ _)
      rfl (by intro j; simp)
  obtain ⟨t,st⟩ := out
  exact write o h.bank h.dest.covered st (by unfold loc at ok; omega) (by decide) (by decide)

theorem subBase (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x48,0x29,0xc7]) :
    Changed r k root (p+3) 7 (reg (stage r k) 7 - reg (stage r k) 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (sub_r64_r64_effect_step p 0x48 0xc7 (by decide) rfl)
    (sub_r64_r64_effect_exact p 0x48 0xc7 (by decide) rfl)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.flags,.rip]; simp; exact ne) rfl

theorem slotProduct (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x69,0xc7,0x09,0xee,0x23,0xb8]) :
    Changed r k root (p+6) 0 ((BitVec.ofInt 32 ((lo (stage r k) 7).toInt * (0xb823ee09#32).toInt)).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+6)
    (imul_r32_r32_imm32_effect_step p 0xc7 rfl 0xb823ee09)
    (imul_r32_r32_imm32_effect_exact p 0xc7 rfl 0xb823ee09)
    h.pc part rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem cmpCurrent (o : Ordinary r) (h : Here r k root 0x2013d2) :
    Cmp r k root 0x2013d8 (decide (D r k 0x20d1f0 32 = (R r k 0).setWidth 32)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := (.rip 0xbe18)
  have eq : am.addr (stage r k) 0x2013d8 = 0x20d1f0 := rfl
  have wr := h.bank.wr (a := 0x20d1f0) (n := 4) (by unfold loc; decide)
  have rd := wr.toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x2013d8) 32 = D r k 0x20d1f0 32 := by
    rw [eq,Backed.load (n := 32) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2013d8
    (cmp_m32_r32_effect_step_data 0x2013d2 0 am (by decide) rfl rfl)
    (cmp_m32_r32_effect_exact_data 0x2013d2 0 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes2013d2) rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  unfold Z
  rw [(Fetched.result edge o).next o]
  change cc t 4 = decide (D r k 0x20d1f0 32 = (R r k 0).setWidth 32)
  rw [←load]
  exact cmpBit (x := memLoad (stage r k).external (am.addr (stage r k) 0x2013d8) 32) (y := (R r k 0).setWidth 32) e.flags

theorem extractSlot (o : Ordinary r) (h : Here r k root p) (di : R r k 7 = proc slot)
    (b0 : Slice p [0xb8,0x10,0xd2,0x20,0])
    (b1 : Slice (p+5) [0x48,0x29,0xc7])
    (b2 : Slice (p+5+3) [0x48,0xc1,0xef,4])
    (b3 : Slice (p+5+3+4) [0x69,0xc7,9,0xee,0x23,0xb8]) :
    Walk r k (k+4) root (p+5+3+4+6) noWrite ∧
    fixedPart (stage r (k+4)) = fixedPart (stage r k) ∧ R r (k+4) 0 = idx slot ∧
    ∀ j, j ≠ 0 → j ≠ 7 → R r (k+4) j = R r k j := by
  have a : Put r k root (p+5) 0 0x20d210 := put h.bank
    (Channel.mov32Imm32Step o h.dest 0xb8 (by unfold MovImmOpcode; decide) 0x20d210 b0)
  have b := put a.atEnd.bank (subBase o a.atEnd.dest b1)
  have c := put b.atEnd.bank (Transfer.op58d9 o b.atEnd.dest b2).1
  have d := put c.atEnd.bank (slotProduct o c.atEnd.dest b3)
  refine ⟨⟨d.atEnd,((a.trail.trans b.trail).trans c.trail).trans d.trail⟩,
    d.fixed.trans (c.fixed.trans (b.fixed.trans a.fixed)),?_,fun j x y => ?_⟩
  · rw [d.val]
    change BitVec.setWidth 64 (BitVec.ofInt 32 (((R r (k+3) 7).setWidth 32).toInt *
      (0xb823ee09#32).toInt)) = _
    have cv : R r (k+3) 7 = R r (k+2) 7 >>> 4 := c.val
    have bv : R r (k+2) 7 = R r (k+1) 7 - R r (k+1) 0 := b.val
    rw [cv,bv,a.val,a.other 7 (by decide),di]
    exact Transfer.recover slot
  · rw [d.other j x,c.other j y,b.other j y,a.other j x]

def fsMask (s : Fin 16) (sp : Word) (y : Nat) :=
  area (field s 736) 8 y ∨ localStack sp y

private theorem currentTail (o : Ordinary r) (hw : FsHardware r) (h : Here r k root 0x2013da)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Room sp 16)
    (low : ret.toNat < 2^32) (dx : R r k 2 = w) (canon : isCanonical48 w = true) :
    Returned r k (k+13) root ret sp 0 (localStack sp) ∧
    Set_Segment_Base w (stage r k).FS = .ok (stage r (k+13)).FS := by
  have pos : R r k 4 - 8 = down sp 8 := by rw [ptr]; rfl
  have u : Pushed r k root 0x2013db (down sp 8) (R r k 5) :=
    push o h.dest pos (room.push h.bank 8 (by decide)) 0x55 (by unfold PushOpcode; decide) bytes2013da
  have a := pushed h.bank u
  have b : Put r (k+1) root 0x2013de 5 (R r (k+1) 4) := put a.atEnd.bank
    (Channel.mov64RRStep o a.atEnd.dest 0x48 0xe5 (by decide) rfl bytes2013db)
  have c : Put r (k+2) root 0x2013e1 7 (R r (k+2) 2) := put b.atEnd.bank
    (Channel.mov64RRStep o b.atEnd.dest 0x48 0xd7 (by decide) rfl bytes2013de)
  have pos' : R r (k+3) 4 - 8 = down sp 16 := by
    rw [c.other 4 (by decide),b.other 4 (by decide),a.ptr]
    exact Sched.downSub sp 8 8
  have v : Pushed r (k+3) root 0x207520 (down sp 16) 0x2013e6 :=
    call o c.atEnd.dest pos' (room.push c.atEnd.bank 16 (by decide)) 0x613a bytes2013e1 (by decide)
  have d := pushed c.atEnd.bank v
  have di : R r (k+4) 7 = w := by
    rw [d.other 7 (by decide),c.val,b.other 2 (by decide),a.other 2 (by decide),dx]
  obtain ⟨e,esp,_,base⟩ := arch_set_fs_base o hw d.atEnd d.ptr d.top (by decide) (di ▸ canon)
  rw [di] at base
  have f : Put r (k+10) root 0x2013e8 0 0 := put e.atEnd.bank
    (Channel.xor32SelfStep o e.atEnd.dest 0xc0 rfl rfl bytes2013e6)
  have bp := a.top.move (b.trail.trans c.trail).below
  have bp' : Contains (M r (k+4)) (down sp 8) (R r k 5) := bp.above (Nat.le_refl _) (by
    intro x lo hi
    apply d.trail.byte x (.inl hi)
    unfold area
    rw [room.downNat 16 (by decide)]
    rw [room.downNat 8 (by decide)] at lo
    have := room.lo
    omega)
  have rsp : R r (k+11) 4 = down sp 8 := by
    rw [f.other 4 (by decide),esp,←pos',BitVec.sub_add_cancel,c.other 4 (by decide),
      b.other 4 (by decide),a.ptr]
  have g : Popped r (k+11) root 0x2013e9 (down sp 8) 5 (R r k 5) :=
    pop o f.atEnd.dest rsp (bp'.move (e.trail.trans f.trail).below)
      0x5d (by unfold PopOpcode; decide) (by decide) bytes2013e8
  have gw := sameWalk f.atEnd.bank g.toNext
  have tr : Trail r k (k+12) (localStack sp) := by
    apply ((((a.trail.after (b.trail.trans c.trail)).join d.trail).after e.trail).after
      (f.trail.trans gw.trail)).widen
    unfold area localStack
    rw [room.downNat 16 (by decide),room.downNat 8 (by decide)]
    have := room.lo
    omega
  have p : R r (k+12) 4 = sp := g.ptr.trans (BitVec.sub_add_cancel sp 8)
  have z := returning o gw.atEnd p (top.above (Nat.le_refl _) (by
    intro x lo hi
    exact tr.byte _ (.inl hi) (fun e => Nat.not_lt_of_ge lo e.2))) low bytes2013e9
  refine ⟨⟨⟨z.atEnd,tr.after z.trail⟩,z.val,(g.regs 0 (by decide) (by decide) |>.trans f.val
    |> (z.other 0 (by decide)).trans)⟩,?_⟩
  have eq (j m : Nat) (h : fixedPart (stage r j) = fixedPart (stage r m)) :
      (stage r j).FS = (stage r m).FS := congrArg (·.FS) h
  rw [eq _ _ z.fixed,eq _ _ g.high.fixed,eq _ _ f.fixed]
  rw [eq _ _ v.high.fixed,eq _ _ c.fixed,eq _ _ b.fixed,eq _ _ u.high.fixed] at base
  exact base

private theorem sameFs {j m : Nat} (h : fixedPart (stage r j) = fixedPart (stage r m)) :
    (stage r j).FS = (stage r m).FS := congrArg (·.FS) h

def FsEffect (r : KernelRun) (j l : Nat) (s : Fin 16) (v : Word) : Prop :=
  D r l (field s 736) 64 = v ∧
  (D r j 0x20d1f0 32 = key (some s) →
    Set_Segment_Base v (stage r j).FS = .ok (stage r l).FS) ∧
  (D r j 0x20d1f0 32 ≠ key (some s) → (stage r l).FS = (stage r j).FS)

private theorem setFs (o : Ordinary r) (hw : FsHardware r) (h : Here r k root 0x2013b9)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Room sp 16)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot) (dx : R r k 2 = w)
    (canon : isCanonical48 w = true) :
    ∃ l, Returned r k l root ret sp 0 (fsMask slot sp) ∧ FsEffect r k l slot w := by
  have a := writeFs o h (a := field slot 736)
    (by rw [di]; exact (layoutPinned slot).2.2.2.2.2.2.2.1) (fieldLoc slot (by decide))
  obtain ⟨b,fb,idx0,regs⟩ := extractSlot o a.atEnd ((a.regs 7).trans di)
    bytes2013c0 bytes2013c5 bytes2013c8 bytes2013cc
  have c := cmpCurrent o b.atEnd
  have beforeBr := (a.trail.after b.trail).after c.trail
  have live : D r (k+5) 0x20d1f0 32 = D r k 0x20d1f0 32 :=
    (a.trail.after b.trail).read _ _ (by decide) (by
      unfold area
      rw [fieldNat _ (by decide)]
      change ∀ y, 0x20d1f0 ≤ y ∧ y < 0x20d1f0 + 4 → _
      omega)
  have flag : cc (stage r (k+6)) 5 = !(decide (D r k 0x20d1f0 32 = key (some slot))) := by
    rw [neBit,c.zero,idx0,keyLow,live]
  have ptr' : R r (k+6) 4 = sp := by
    rw [c.regs,regs 4 (by decide) (by decide),a.regs,ptr]
  have fs : (stage r (k+6)).FS = (stage r k).FS :=
    sameFs (c.fixed.trans (fb.trans a.fixed))
  have fieldLo : (field slot 736).toNat + 8 ≤ 0x1200000 := by
    rw [fieldNat _ (by decide)]; omega
  have far : ∀ y, area (field slot 736) 8 y → y < sp.toNat := by
    have := room.lo
    unfold area
    omega
  have stackTop : Contains (M r (k+6)) sp ret :=
    top.above (Nat.le_refl _) (by
      intro x lo hi
      exact beforeBr.byte _ (.inl hi) (fun e => Nat.not_lt_of_ge lo (far _ e)))
  by_cases cur : D r k 0x20d1f0 32 = key (some slot)
  · have d : Keep r (k+6) root 0x2013da :=
      keep c.atEnd.bank (cond8 o c.atEnd.dest 5 0x10 false (by rw [flag,decide_eq_true cur]; rfl)
        bytes2013d8 (by decide))
    obtain ⟨e,updated⟩ := currentTail o hw d.atEnd ((d.regs 4).trans ptr')
      (stackTop.move d.trail.below) room low
      (by rw [d.regs,c.regs,regs 2 (by decide) (by decide),a.regs,dx]) canon
    have tail := ((b.trail.trans c.trail).trans d.trail).before e.trail
    refine ⟨k+20,⟨⟨e.atEnd,a.trail.join tail⟩,e.rsp,e.answer⟩,?_,fun _ => ?_,fun n => False.elim (n cur)⟩
    · exact (tail.read _ _ (by omega) (by unfold area localStack; omega)).trans (a.val.trans dx)
    · rw [sameFs d.fixed,fs] at updated
      exact updated
  · have d : Keep r (k+6) root 0x2013ea :=
      keep c.atEnd.bank (cond8 o c.atEnd.dest 5 0x10 true (by rw [flag,decide_eq_false cur]; rfl)
        bytes2013d8 (by decide))
    have e : Put r (k+7) root 0x2013ec 0 0 := put d.atEnd.bank
      (Channel.xor32SelfStep o d.atEnd.dest 0xc0 rfl rfl bytes2013ea)
    have f := returning o e.atEnd ((e.other 4 (by decide)).trans ((d.regs 4).trans ptr'))
      (stackTop.move (d.trail.trans e.trail).below) low bytes2013ec
    have tail := (((b.trail.trans c.trail).trans d.trail).trans e.trail).trans f.trail
    refine ⟨k+9,⟨⟨f.atEnd,(a.trail.after tail).widen (fun _ z => Or.inl z)⟩,f.val,
      (f.other 0 (by decide)).trans e.val⟩,?_,fun y => False.elim (cur y),fun _ => ?_⟩
    · exact (tail.read _ _ (by omega) (fun _ _ z => z)).trans (a.val.trans dx)
    · exact (sameFs (f.fixed.trans (e.fixed.trans d.fixed))).trans fs

theorem canonicalLow (v : Word) (bound : v.toNat < 2^47) : isCanonical48 v = true := by
  have hi : v.extractLsb' 47 17 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt bound]
    rfl
  rw [isCanonical48,hi]
  rfl

def archRequest (cmd v : Word) : Prop := cmd = 0x1002 ∧ v.toNat < 2^47
instance (cmd v : Word) : Decidable (archRequest cmd v) := by unfold archRequest; infer_instance

end VmClock
open VmClock

theorem sys_arch_prctl (o : Ordinary r) (hw : FsHardware r) (h : Here r k root 0x2013a0)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Room sp 16)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot) :
    ∃ l, if archRequest (R r k 6) (R r k 2) then
      Returned r k l root ret sp 0 (fsMask slot sp) ∧ FsEffect r k l slot (R r k 2)
    else Returned r k l root ret sp invalid noWrite := by
  have a : Put r k root 0x2013a7 0 invalid := put h.bank
    (Trap.mov64Imm32Step o h.dest 0x48 0xc0 (by decide) rfl rfl 0xffffffea bytes2013a0)
  obtain ⟨cmp,hf⟩ := Channel.cmp64Imm32Step o a.atEnd.dest 0x48 0xfe 0x1002 (by decide) rfl rfl bytes2013a7
  have b : Keep r (k+1) root 0x2013ae := keep a.atEnd.bank cmp
  change flags _ = cmpSpec (R r (k+1) 6) (0x1002 : Word) at hf
  rw [a.other 6 (by decide)] at hf
  have flag := diffFlag hf
  by_cases cmd : R r k 6 = 0x1002
  case neg =>
    have c : Keep r (k+2) root 0x2013e9 := keep b.atEnd.bank
      (cond8 o b.atEnd.dest 5 0x39 true (flag.trans (decide_eq_true cmd)) bytes2013ae (by decide))
    refine ⟨k+4,?_⟩
    rw [ite_eq_right (show ¬ archRequest (R r k 6) (R r k 2) from fun h => cmd h.1)]
    exact sameRet o c.atEnd ((a.trail.trans b.trail).trans c.trail)
      (by rw [c.regs,b.regs,a.other 4 (by decide),ptr]) top low
      (by rw [c.regs,b.regs,a.val]) bytes2013e9
  have c : Keep r (k+2) root 0x2013b0 := keep b.atEnd.bank
    (cond8 o b.atEnd.dest 5 0x39 false (flag.trans (decide_eq_false (fun n => n cmd)))
      bytes2013ae (by decide))
  have d : Put r (k+3) root 0x2013b3 1 (R r (k+3) 2) := put c.atEnd.bank
    (Channel.mov64RRStep o c.atEnd.dest 0x48 0xd1 (by decide) rfl bytes2013b0)
  obtain ⟨shr,f⟩ := Trap.shr64Imm8Step o d.atEnd.dest 0x48 0xe9 0x2f (by decide) rfl rfl bytes2013b3
  have e : Put r (k+4) root 0x2013b7 1 (R r (k+4) 1 >>> 47) := put d.atEnd.bank shr
  have hz : cc (stage r (k+5)) 5 = !((R r (k+4) 1 >>> 47) == 0) := f (by decide)
  rw [d.val,c.regs,b.regs,a.other 2 (by decide)] at hz
  have eq : ((R r k 2 >>> 47) == 0) = decide ((R r k 2).toNat < 2^47) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,←BitVec.toNat_inj,
      BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change _ / _ = 0 ↔ _
    omega
  rw [eq] at hz
  have pre := (((a.trail.trans b.trail).trans c.trail).trans d.trail).trans e.trail
  have regs (j) (x : j ≠ 0) (y : j ≠ 1) : R r (k+5) j = R r k j := by
    rw [e.other j y,d.other j y,c.regs,b.regs,a.other j x]
  by_cases bound : (R r k 2).toNat < 2^47
  case neg =>
    have g : Keep r (k+5) root 0x2013e9 := keep e.atEnd.bank
      (cond8 o e.atEnd.dest 5 0x30 true (by rw [hz,decide_eq_false bound]; rfl) bytes2013b7 (by decide))
    refine ⟨k+7,?_⟩
    rw [ite_eq_right (show ¬ archRequest (R r k 6) (R r k 2) from fun h => bound h.2)]
    exact sameRet o g.atEnd (pre.trans g.trail)
      (by rw [g.regs,regs 4 (by decide) (by decide),ptr]) top low
      (by rw [g.regs,e.other 0 (by decide),d.other 0 (by decide),c.regs,b.regs,a.val]) bytes2013e9
  have g : Keep r (k+5) root 0x2013b9 := keep e.atEnd.bank
    (cond8 o e.atEnd.dest 5 0x30 false (by rw [hz,decide_eq_true bound]; rfl) bytes2013b7 (by decide))
  have tr := pre.trans g.trail
  obtain ⟨l,out,eff⟩ := setFs o hw g.atEnd
    (by rw [g.regs,regs 4 (by decide) (by decide),ptr])
    (top.move tr.below) room low
    (slot := slot) (by rw [g.regs,regs 7 (by decide) (by decide),di])
    (by rw [g.regs,regs 2 (by decide) (by decide)]) (canonicalLow _ bound)
  refine ⟨l,?_⟩
  rw [ite_eq_left (show archRequest (R r k 6) (R r k 2) from ⟨cmd,bound⟩)]
  refine ⟨⟨⟨out.atEnd,tr.before out.trail⟩,out.rsp,out.answer⟩,?_⟩
  have fs := sameFs (g.fixed.trans (e.fixed.trans (d.fixed.trans
    (c.fixed.trans (b.fixed.trans a.fixed)))))
  unfold FsEffect at eff
  rw [tr.read 0x20d1f0 32 (by decide) (fun _ _ z => z),fs] at eff
  exact eff

end JobChannel.HTTPS.Agent.Low
