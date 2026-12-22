import Harness.Proofs.VmFrames
import Harness.Proofs.PipeReturnValues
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

theorem readField (s : Fin 16) (bank : Bank r k) {off : Nat} (bound : off + 8 ≤ 912) :
    Backed (M r k) (field s off) 8 := by
  have rd := (bank.wr (fieldLoc s bound)).toBacked
  rw [stage_ram] at rd
  exact rd

theorem stackField (tr : Trail r k l (localStack sp)) (s : Fin 16)
    {off : Nat} (bound : off + 8 ≤ 912) : D r l (field s off) 64 = D r k (field s off) 64 := by
  have := fieldNat s (j := off) (by omega)
  exact tr.read _ _ (by omega) (by unfold area localStack; omega)

private theorem compareBreak (o : Ordinary r) (h : Here r k root 0x2010b4)
    (bx : R r k 3 = proc slot) : Keep r k root 0x2010bb ∧
    cc (stage r (k+1)) 7 = decide ((R r k 6).toNat < (D r k (field slot 744) 64).toNat) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .base 3 (.d32 0x2e8)
  have eq : am.addr (stage r k) 0x2010bb = field slot 744 := by
    change R r k 3 + 744 = _
    rw [bx]
    exact (show ∀ s : Fin 16, proc s + 744 = field s 744 from by decide +kernel) slot
  have rd := (h.bank.wr (fieldLoc slot (off := 744) (size := 8) (by decide))).toBacked
  have load : memLoad (stage r k).external (am.addr (stage r k) 0x2010bb) 64 = D r k (field slot 744) 64 := by
    rw [eq,Backed.load (n := 64) rd,stage_ram]
  rw [←eq] at rd
  obtain ⟨t,edge,e⟩ := plain h.dest 0x2010bb
    (cmp_m64_r64_effect_step_data 0x2010b4 0x48 (by decide) 6 am (by decide) rfl rfl)
    (cmp_m64_r64_effect_exact_data 0x2010b4 0x48 (by decide) 6 am (by decide) rfl rfl)
    ⟨h.dest.pc,rd.limit,rd⟩ (by unfold am; exact bytes2010b4) rfl rfl
  refine ⟨keep h.bank (Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)),?_⟩
  rw [(Fetched.result edge o).next o]
  change cc t 7 = _
  have hf : flags t = cmpSpec (memLoad (stage r k).external (am.addr (stage r k) 0x2010bb) 64)
      (R r k 6) := exactFlags e.flags
  rw [cc,hf,load,Channel.cmpSpec_ja]

private theorem oldBreak (o : Ordinary r) (h : Here r l root 0x201153)
    (tr : Trail r k l (localStack sp)) (bx : R r l 3 = proc slot)
    (ptr : R r l 4 = down sp 56) (words : Words (M r l) (down sp 48) (pickWords r k ret))
    (low : ret.toNat < 2^32) :
    Returned r k (l+10) root ret sp (D r k (field slot 752) 64) (localStack sp) := by
  have eq : R r l 3 + 752 = field slot 752 := by
    rw [bx]
    exact (show ∀ s : Fin 16, proc s + 752 = field s 752 from by decide +kernel) slot
  have a : Put r l root 0x20115a 0 (D r l (field slot 752) 64) := put h.bank
    (Dispatch.load64Step o h.dest 0x48 (by decide) 0 (.base 3 (.d32 752)) (by decide)
      rfl rfl bytes201153 eq (readField slot h.bank (by decide)))
  have b : Keep r (l+1) root 0x201179 := keep a.atEnd.bank (jump8 o a.atEnd.dest 0x1d bytes20115a (by decide))
  have c : Put r (l+2) root 0x20117d 4 (R r (l+2) 4 + 8) := put b.atEnd.bank
    (Channel.add64Imm8Step o b.atEnd.dest 0x48 0xc4 8 (by decide) rfl rfl bytes201179)
  have ps : R r (l+3) 4 = down sp 48 := by
    rw [c.val,b.regs,a.other 4 (by decide),ptr,←show down sp 48 - 8 = down sp 56 from downSub sp 48 8]
    exact BitVec.sub_add_cancel _ _
  have mid := (a.trail.trans b.trail).trans c.trail
  obtain ⟨t,stk,res,_⟩ := framePop o c.atEnd bytes20117d bytes20117e bytes201180
    bytes201182 bytes201184 bytes201186 bytes201187 ps k (words.above (Above.plain mid.below)) low
  refine ⟨⟨t.atEnd,tr.after (mid.trans t.trail)⟩,stk,?_⟩
  rw [res,c.other 0 (by decide),b.regs,a.val,stackField tr slot (by decide)]

def outsideBreak (mem : Ram) (s : Fin 16) (v : Word) : Prop :=
  0x102000000 < v.toNat ∨ v.toNat < (memLoad mem (field s 744) 64).toNat

end VmClock
open VmClock

theorem sys_brk_outside (o : Ordinary r) (h : Here r k root 0x201090)
    (room : Room sp 56) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot)
    (bad : outsideBreak (M r k) slot (R r k 6)) :
    ∃ l, Returned r k l root ret sp (D r k (field slot 752) 64) (localStack sp) := by
  obtain ⟨s,ps,_,regs,words⟩ := framePush o h bytes201090 bytes201091 bytes201094
    bytes201096 bytes201098 bytes20109a bytes20109c (room.weaken (by decide)) ptr top
  have u : Pushed r (k+7) root 0x20109e (down sp 56) (R r (k+7) 0) :=
    push o s.atEnd.dest (by change R r (k+7) 4 - 8 = _; rw [ps]; exact downSub sp 48 8) (room.push s.atEnd.bank 56 (by decide))
      0x50 (by unfold PushOpcode; decide) bytes20109d
  have a := pushed s.atEnd.bank u
  have bot := room.lo
  have ws : Words (M r (k+8)) (down sp 48) (pickWords r k ret) := by
    apply words.above
    intro x lo hi
    apply a.trail.byte x (.inl hi)
    rw [room.downNat 48 (by decide)] at lo
    unfold area
    rw [room.downNat 56 (by decide)]
    omega
  have saved := s.trail.trans (a.trail.widen (by
    unfold area localStack
    rw [room.downNat 56 (by decide)]
    omega))
  have b : Put r (k+8) root 0x2010a1 3 (R r (k+8) 7) :=
    put a.atEnd.bank (Channel.mov64RRStep o a.atEnd.dest 0x48 0xfb (by decide) rfl bytes20109e)
  have c : Put r (k+9) root 0x2010ab 0 0x102000000 := put b.atEnd.bank
    (Dispatch.mov64Imm64Step o b.atEnd.dest 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide)
      0x102000000 bytes2010a1)
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o c.atEnd.dest 0x48 0xc6 (by decide) rfl bytes2010ab
  have d : Keep r (k+10) root 0x2010ae := keep c.atEnd.bank cmp
  have si : R r (k+10) 6 = R r k 6 := by
    rw [c.other 6 (by decide),b.other 6 (by decide),a.other 6 (by decide),regs 6 (by decide) (by decide)]
  have flag : cc (stage r (k+11)) 7 = decide (0x102000000 < (R r k 6).toNat) := by
    change flags _ = cmpSpec (R r (k+10) 6) (R r (k+10) 0) at hf
    rw [cc,hf,c.val,si,Channel.cmpSpec_ja]
    rfl
  have bx : R r (k+11) 3 = proc slot := by
    rw [d.regs,c.other 3 (by decide),b.val,a.other 7 (by decide),regs 7 (by decide) (by decide),di]
  have ptr' : R r (k+11) 4 = down sp 56 := by rw [d.regs,c.other 4 (by decide),b.other 4 (by decide),a.ptr]
  have mid := (b.trail.trans c.trail).trans d.trail
  by_cases big : 0x102000000 < (R r k 6).toNat
  · have e : Keep r (k+11) root 0x201153 := keep d.atEnd.bank
      (cond32 o d.atEnd.dest 7 0x9f true (flag.trans (decide_eq_true big)) bytes2010ae (by decide))
    exact ⟨_,oldBreak o e.atEnd (saved.after (mid.trans e.trail)) ((e.regs 3).trans bx)
      ((e.regs 4).trans ptr') (ws.above (Above.plain (mid.trans e.trail).below)) low⟩
  have e : Keep r (k+11) root 0x2010b4 := keep d.atEnd.bank
    (cond32 o d.atEnd.dest 7 0x9f false (flag.trans (decide_eq_false big)) bytes2010ae (by decide))
  obtain ⟨f,lt⟩ := compareBreak o e.atEnd ((e.regs 3).trans bx)
  have tr := saved.after (mid.trans e.trail)
  rw [e.regs,d.regs,si,stackField tr slot (by decide)] at lt
  have g : Keep r (k+13) root 0x201153 := keep f.atEnd.bank
    (cond32 o f.atEnd.dest 7 0x92 true (lt.trans (decide_eq_true (Or.resolve_left bad big)))
      bytes2010bb (by decide))
  have tr' := ((mid.trans e.trail).trans f.trail).trans g.trail
  exact ⟨_,oldBreak o g.atEnd (saved.after tr') (by rw [g.regs,f.regs,e.regs,bx])
    (by rw [g.regs,f.regs,e.regs,ptr']) (ws.above (Above.plain tr'.below)) low⟩

theorem brkInside (o : Ordinary r) (h : Here r k root 0x201090)
    (room : Room sp 56) (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret)
    (di : R r k 7 = proc slot)
    (bad : ¬outsideBreak (M r k) slot (R r k 6)) :
    Walk r k (k+14) root 0x2010c1 (localStack sp) ∧
    R r (k+14) 4 = down sp 56 ∧ R r (k+14) 5 = down sp 8 ∧ R r (k+14) 3 = proc slot ∧
    R r (k+14) 6 = R r k 6 ∧ Words (M r (k+14)) (down sp 48) (pickWords r k ret) := by
  obtain ⟨s,ps,bp,regs,words⟩ := framePush o h bytes201090 bytes201091 bytes201094
    bytes201096 bytes201098 bytes20109a bytes20109c (room.weaken (by decide)) ptr top
  have u : Pushed r (k+7) root 0x20109e (down sp 56) (R r (k+7) 0) :=
    push o s.atEnd.dest (by change R r (k+7) 4 - 8 = _; rw [ps]; exact downSub sp 48 8) (room.push s.atEnd.bank 56 (by decide))
      0x50 (by unfold PushOpcode; decide) bytes20109d
  have a := pushed s.atEnd.bank u
  have bot := room.lo
  have ws : Words (M r (k+8)) (down sp 48) (pickWords r k ret) := by
    apply words.above
    intro x lo hi
    apply a.trail.byte x (.inl hi)
    rw [room.downNat 48 (by decide)] at lo
    unfold area
    rw [room.downNat 56 (by decide)]
    omega
  have saved := s.trail.trans (a.trail.widen (by
    unfold area localStack
    rw [room.downNat 56 (by decide)]
    omega))
  have b : Put r (k+8) root 0x2010a1 3 (R r (k+8) 7) :=
    put a.atEnd.bank (Channel.mov64RRStep o a.atEnd.dest 0x48 0xfb (by decide) rfl bytes20109e)
  have c : Put r (k+9) root 0x2010ab 0 0x102000000 := put b.atEnd.bank
    (Dispatch.mov64Imm64Step o b.atEnd.dest 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide)
      0x102000000 bytes2010a1)
  obtain ⟨cmp,hf⟩ := Channel.cmp64RRStep o c.atEnd.dest 0x48 0xc6 (by decide) rfl bytes2010ab
  have d : Keep r (k+10) root 0x2010ae := keep c.atEnd.bank cmp
  have si : R r (k+10) 6 = R r k 6 := by
    rw [c.other 6 (by decide),b.other 6 (by decide),a.other 6 (by decide),regs 6 (by decide) (by decide)]
  have flag : cc (stage r (k+11)) 7 = decide (0x102000000 < (R r k 6).toNat) := by
    change flags _ = cmpSpec (R r (k+10) 6) (R r (k+10) 0) at hf
    rw [cc,hf,c.val,si,Channel.cmpSpec_ja]
    rfl
  have bx : R r (k+11) 3 = proc slot := by
    rw [d.regs,c.other 3 (by decide),b.val,a.other 7 (by decide),regs 7 (by decide) (by decide),di]
  have ptr' : R r (k+11) 4 = down sp 56 := by rw [d.regs,c.other 4 (by decide),b.other 4 (by decide),a.ptr]
  have mid := (b.trail.trans c.trail).trans d.trail
  have big : ¬0x102000000 < (R r k 6).toNat := fun z => bad (.inl z)
  have e : Keep r (k+11) root 0x2010b4 := keep d.atEnd.bank
    (cond32 o d.atEnd.dest 7 0x9f false (flag.trans (decide_eq_false big)) bytes2010ae (by decide))
  obtain ⟨f,lt⟩ := compareBreak o e.atEnd ((e.regs 3).trans bx)
  have tr := saved.after (mid.trans e.trail)
  rw [e.regs,d.regs,si,stackField tr slot (by decide)] at lt
  have small : ¬(R r k 6).toNat < (D r k (field slot 744) 64).toNat := fun z => bad (.inr z)
  have g : Keep r (k+13) root 0x2010c1 := keep f.atEnd.bank
    (cond32 o f.atEnd.dest 7 0x92 false (lt.trans (decide_eq_false small)) bytes2010bb (by decide))
  have tr' := ((mid.trans e.trail).trans f.trail).trans g.trail
  refine ⟨⟨g.atEnd,saved.after tr'⟩,?_,?_,?_,?_,ws.above (Above.plain tr'.below)⟩
  · rw [g.regs,f.regs,e.regs,ptr']
  · rw [g.regs,f.regs,e.regs,d.regs,c.other 5 (by decide),b.other 5 (by decide),a.other 5 (by decide),bp]
  · rw [g.regs,f.regs,e.regs,bx]
  · rw [g.regs,f.regs,e.regs,d.regs,si]

end JobChannel.HTTPS.Agent.Low
