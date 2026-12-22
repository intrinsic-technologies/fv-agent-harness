import Harness.Proofs.PipeEntryFlow
import Harness.Proofs.IoStackCopy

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

def iovSp (r : KernelRun) (k : Nat) := reg (stage r k) 4 - 48 - 264

structure IovPrefix (r : KernelRun) (k l : Nat) (root pc ret : Word) : Prop where
  dest : Reached r l root pc
  many : cc (stage r l) 7 = decide (16 < (reg (stage r k) 1).toNat)
  err : reg (stage r l) 12 = 0xffffffffffffffea
  ptr : reg (stage r l) 4 = iovSp r k
  bp : reg (stage r l) 5 = reg (stage r k) 4 - 8
  keep : ∀ j, j ≠ 4 → j ≠ 5 → j ≠ 12 → reg (stage r l) j = reg (stage r k) j
  image : Words (r.state l).cpu.external (reg (stage r k) 4 - 48) (readStack r k ret).tail
  fd : Contains (r.state l).cpu.external (reg (stage r k) 4 - 48 - 8) (reg (stage r k) 6)
  flow : Flow r k l (StackPart (reg (stage r k) 4))

private theorem iovScale (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0x48,0xc1,0xe1,4]) :
    Changed r k root (p+4) 1 (reg (stage r k) 1 <<< 4) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+4)
    (shl_r64_imm8_effect_step p 0x48 0xe1 4 (by decide) rfl rfl)
    (shl_r64_imm8_effect_exact p 0x48 0xe1 4 (by decide) rfl rfl)
    h.pc bs rfl rfl
  exact Fetched.change step o e.writes fun j ne => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

structure IovCopy (r : KernelRun) (k l : Nat) (root ra ret buf : Word) (who : Fin 16) (n : Nat) : Prop where
  arg : AtCall r l root 0x205970 ra (iovSp r k - 8) (Roles.procAddr who) (iovSp r k) buf (num (n*16))
  space : Space (r.state l).cpu.external (iovSp r k - 8) 11
  image : Words (r.state l).cpu.external (reg (stage r k) 4 - 48) (readStack r k ret).tail
  proc : reg (stage r l) 15 = Roles.procAddr who
  count : reg (stage r l) 3 = num n
  bp : reg (stage r l) 5 = reg (stage r k) 4 - 8
  fd : Contains (r.state l).cpu.external (reg (stage r k) 4 - 48 - 8) (reg (stage r k) 6)
  flow : Flow r k l (StackPart (reg (stage r k) 4))

theorem iovLe (a : Entering r k root p ret 7) :
    (iovSp r k).toNat ≤ (reg (stage r k) 4 - 48 - 8).toNat ∧
    (reg (stage r k) 4 - 48 - 8).toNat ≤ (reg (stage r k) 4 - 48).toNat ∧
    (reg (stage r k) 4 - 48).toNat ≤ (reg (stage r k) 4).toNat := by
  have lo := a.stack.words.first.lo
  unfold iovSp
  simp only [BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl,
    show (8 : Word).toNat = 8 from rfl,show (264 : Word).toNat = 264 from rfl]
  omega

theorem sysReadv_prefix (o : Ordinary r) (a : Entering r k root 0x2028c0 ret 7) :
    IovPrefix r k (k+11) root 0x2028e3 ret := by
  have h : Entering r k root 0x2028c0 ret 6 := ⟨a.dest,a.stack.limit (by decide),a.low⟩
  have f := ioSave o h b2028c0 b2028c1 b2028c4 b2028c6 b2028c8 b2028ca b2028cc
  have s0 : Changed r (k+7) root 0x2028d4 4 (reg (stage r (k+7)) 4 - 264) :=
    ioSub32 o f.dest 264 b2028cd
  have room : Cell (r.state k).cpu.external (reg (stage r k) 4 - 48 - 8) := by
    have eq : reg (stage r k) 4 - 8 - 8 - 8 - 8 - 8 - 8 = reg (stage r k) 4 - 48 := by
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (reg (stage r k) 4 + ·) (by decide)
    rw [←eq]
    exact a.stack.free.rest.rest.rest.rest.rest.rest.fst
  have front := f.flow.trans (.plain s0.still)
  have cell := front.cell room
  have addr : (AddrMode.base 5 (.d8 0xd0)).addr (stage r (k+8)) 0x2028d8 =
      reg (stage r k) 4 - 48 - 8 := by
    change reg (stage r (k+8)) 5 + 0xffffffffffffffd0 = _
    rw [s0.other 5 (by decide),f.bp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  obtain ⟨d,mem,_,_,regs,write⟩ := Trap.store64Step o s0.dest 0x48 (by decide)
    (.base 5 (.d8 0xd0)) (by decide) rfl rfl 6 b2028d4 addr cell.writable cell.hi
  have fd : Contains (r.state (k+9)).cpu.external (reg (stage r k) 4 - 48 - 8) (reg (stage r k) 6) := by
    refine ⟨write.cell cell,?_⟩
    exact (memLoad_after_store_self mem cell.hi (by decide) (by decide)).trans
      ((s0.other 6 (by decide)).trans (f.regs 6 (by decide) (by decide)))
  have s2 : Changed r (k+9) root 0x2028df 12 0xffffffffffffffea :=
    mov64Imm32Step o d 0x49 0xc4 (by decide) rfl rfl 0xffffffea b2028d8
  obtain ⟨s3,fc⟩ := cmp64Imm8Step o s2.dest 0x48 0xf9 16 (by decide) rfl rfl b2028df
  have tail := s2.still.trans s3.still
  have w : Flow r (k+8) (k+9) (StackPart (reg (stage r k) 4 - 48)) := by
    refine write.allow fun x hx => ⟨Nat.le_trans cell.lo hx.1,Nat.lt_of_lt_of_le hx.2 (sub8Bound cell)⟩
  have mid := w.trans (.plain tail)
  refine ⟨s3.dest,?_,(s3.regs 12).trans s2.val,?_,?_,?_,
    ioWords (f.words.above (.plain s0.below)) mid,fd.move tail.frame,
    front.trans (ioWiden mid (iovLe a).2.2)⟩
  · rw [cc,fc,cmpSpec_ja]
    change decide (16 < (reg (stage r (k+10)) 1).toNat) = _
    rw [s2.other 1 (by decide),regs,s0.other 1 (by decide),f.regs 1 (by decide) (by decide)]
  · rw [s3.regs,s2.other 4 (by decide),regs,s0.val,f.pos]
    rfl
  · rw [s3.regs,s2.other 5 (by decide),regs,s0.other 5 (by decide),f.bp]
  · intro j j4 j5 j12
    rw [s3.regs,s2.other j j12,regs,s0.other j j4,f.regs j j4 j5]

theorem sysReadv_return {v : Word} (o : Ordinary r) (h : Reached r k root 0x20299f)
    (s : reg (stage r k) 4 = iovSp r entry)
    (saved : Words (r.state k).cpu.external (reg (stage r entry) 4 - 48) (readStack r entry ret).tail)
    (low : ret.toNat < 2^32) (ax : reg (stage r k) 12 = v)
    (flow : Flow r entry k P) :
    SyscallResult r entry (k+9) root ret (reg (stage r entry) 4) v P := by
  have b : Changed r k root 0x2029a2 0 (reg (stage r k) 12) :=
    mov64RRStep o h 0x4c 0xe0 (by decide) rfl b20299f
  have a : Changed r (k+1) root 0x2029a9 4 (reg (stage r (k+1)) 4 + 264) :=
    ioAdd32 o b.dest 264 b2029a2
  have pos : reg (stage r (k+2)) 4 = reg (stage r entry) 4 - 48 := by
    rw [a.val,b.other 4 (by decide),s,iovSp,BitVec.sub_add_cancel]
  have tail := b.still.trans a.still
  have done := ioRestore o a.dest pos (saved.above (.plain tail.frame)) low b2029a9 b2029aa b2029ac
    b2029ae b2029b0 b2029b2 b2029b3
  rw [a.other 0 (by decide),b.val,ax] at done
  exact ioRebase done (flow.trans (.plain tail))

theorem sysReadv_einval (o : Ordinary r) (a : Entering r k root 0x2028c0 ret 7)
    (many : 16 < (reg (stage r k) 1).toNat) :
    SyscallResult r k (k+21) root ret (reg (stage r k) 4) 0xffffffffffffffea (StackPart (reg (stage r k) 4)) := by
  have f := sysReadv_prefix o a
  have s := cond32 o f.dest 7 0xb6 true (f.many.trans (decide_eq_true many)) b2028e3 (by decide)
  exact sysReadv_return o s.dest ((s.regs 4).trans f.ptr) (f.image.above (.plain s.below)) a.low
    ((s.regs 12).trans f.err) (f.flow.trans (.plain s.still))

theorem sysReadv_to_copy (o : Ordinary r) (a : Entering r k root 0x2028c0 ret 7)
    (di : reg (stage r k) 7 = Roles.procAddr who) (dx : reg (stage r k) 2 = buf)
    (cnt : reg (stage r k) 1 = num n) (cap : n ≤ 16)
    (room : Space (r.state k).cpu.external (iovSp r k) 12) :
    IovCopy r k (k+17) root 0x2028ff ret buf who n := by
  have f := sysReadv_prefix o a
  have le : (reg (stage r k) 1).toNat ≤ 16 := by
    rw [cnt,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact cap
  have s0 := cond32 o f.dest 7 0xb6 false (f.many.trans (decide_eq_false (Nat.not_lt.mpr le))) b2028e3 (by decide)
  have s1 : Changed r (k+12) root 0x2028ec 3 (reg (stage r (k+12)) 1) :=
    mov64RRStep o s0.dest 0x48 0xcb (by decide) rfl b2028e9
  have s2 : Changed r (k+13) root 0x2028ef 15 (reg (stage r (k+13)) 7) :=
    mov64RRStep o s1.dest 0x49 0xff (by decide) rfl b2028ec
  have s3 := iovScale o s2.dest b2028ef
  have s4 : Changed r (k+15) root 0x2028fa 6 (reg (stage r (k+15)) 5 + 0xfffffffffffffed0) :=
    lea64Step o s3.dest 0x48 (by decide) 6 (.base 5 (.d32 0xfffffed0)) (by decide) rfl rfl b2028f3
  have st : Still r (k+11) (k+16) :=
    (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans s4.still
  have ptr : reg (stage r (k+16)) 4 = iovSp r k := by
    rw [s4.other 4 (by decide),s3.other 4 (by decide),s2.other 4 (by decide),s1.other 4 (by decide),s0.regs,f.ptr]
  have front := f.flow.trans (.plain st)
  have avail := flowSpace front room
  have step : Pushed r (k+16) root 0x205970 (iovSp r k - 8) 0x2028ff :=
    call o s4.dest (by rw [ptr]) avail.fst 0x3071 b2028fa (by decide)
  obtain ⟨l0,l1,l2⟩ := iovLe a
  have after : Flow r (k+11) (k+17) (StackPart (reg (stage r k) 4 - 48 - 8)) :=
    (Flow.plain st).trans (Flow.push step (Nat.le_trans (sub8Bound avail.fst) l0))
  have fd := flowContains after f.fd (fun j hj hit => by
    have hi := f.fd.hi
    have eq := small_add (a := reg (stage r k) 4 - 48 - 8) (i := j) (by omega)
    have := hit.2
    omega)
  have di' : reg (stage r (k+13)) 7 = Roles.procAddr who := by
    rw [s1.other 7 (by decide),s0.regs,f.keep 7 (by decide) (by decide) (by decide),di]
  have cnt' : reg (stage r (k+12)) 1 = num n := by
    rw [s0.regs,f.keep 1 (by decide) (by decide) (by decide),cnt]
  have bp : reg (stage r (k+15)) 5 = reg (stage r k) 4 - 8 := by
    rw [s3.other 5 (by decide),s2.other 5 (by decide),s1.other 5 (by decide),s0.regs,f.bp]
  refine ⟨⟨step.dest,step.ptr,step.keep avail.fst,step.top,?_,?_,?_,?_⟩,avail.rest.move (fun _ c => step.keep c),
    ioWords f.image (ioWiden after l1),?_,?_,?_,fd,f.flow.trans (ioWiden after (Nat.le_trans l1 l2))⟩
  · rw [step.regs 7 (by decide),s4.other 7 (by decide),s3.other 7 (by decide),s2.other 7 (by decide),di']
  · rw [step.regs 6 (by decide),s4.val,bp,iovSp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  · rw [step.regs 2 (by decide),s4.other 2 (by decide),s3.other 2 (by decide),s2.other 2 (by decide),
        s1.other 2 (by decide),s0.regs,f.keep 2 (by decide) (by decide) (by decide),dx]
  · rw [step.regs 1 (by decide),s4.other 1 (by decide),s3.val,s2.other 1 (by decide),s1.other 1 (by decide),cnt']
    apply BitVec.eq_of_toNat_eq
    unfold num
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega : n < 2^64)]
  · rw [step.regs 15 (by decide),s4.other 15 (by decide),s3.other 15 (by decide),s2.val,di']
  · rw [step.regs 3 (by decide),s4.other 3 (by decide),s3.other 3 (by decide),s2.other 3 (by decide),s1.val,cnt']
  · rw [step.regs 5 (by decide),s4.other 5 (by decide),bp]

theorem sysWritev_prefix (o : Ordinary r) (a : Entering r k root 0x2029c0 ret 7) :
    IovPrefix r k (k+11) root 0x2029e3 ret := by
  have h : Entering r k root 0x2029c0 ret 6 := ⟨a.dest,a.stack.limit (by decide),a.low⟩
  have f := ioSave o h b2029c0 b2029c1 b2029c4 b2029c6 b2029c8 b2029ca b2029cc
  have s0 : Changed r (k+7) root 0x2029d4 4 (reg (stage r (k+7)) 4 - 264) :=
    ioSub32 o f.dest 264 b2029cd
  have room : Cell (r.state k).cpu.external (reg (stage r k) 4 - 48 - 8) := by
    have eq : reg (stage r k) 4 - 8 - 8 - 8 - 8 - 8 - 8 = reg (stage r k) 4 - 48 := by
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (reg (stage r k) 4 + ·) (by decide)
    rw [←eq]
    exact a.stack.free.rest.rest.rest.rest.rest.rest.fst
  have front := f.flow.trans (.plain s0.still)
  have cell := front.cell room
  have addr : (AddrMode.base 5 (.d8 0xd0)).addr (stage r (k+8)) 0x2029d8 =
      reg (stage r k) 4 - 48 - 8 := by
    change reg (stage r (k+8)) 5 + 0xffffffffffffffd0 = _
    rw [s0.other 5 (by decide),f.bp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  obtain ⟨d,mem,_,_,regs,write⟩ := Trap.store64Step o s0.dest 0x48 (by decide)
    (.base 5 (.d8 0xd0)) (by decide) rfl rfl 6 b2029d4 addr cell.writable cell.hi
  have fd : Contains (r.state (k+9)).cpu.external (reg (stage r k) 4 - 48 - 8) (reg (stage r k) 6) := by
    refine ⟨write.cell cell,?_⟩
    exact (memLoad_after_store_self mem cell.hi (by decide) (by decide)).trans
      ((s0.other 6 (by decide)).trans (f.regs 6 (by decide) (by decide)))
  have s2 : Changed r (k+9) root 0x2029df 12 0xffffffffffffffea :=
    mov64Imm32Step o d 0x49 0xc4 (by decide) rfl rfl 0xffffffea b2029d8
  obtain ⟨s3,fc⟩ := cmp64Imm8Step o s2.dest 0x48 0xf9 16 (by decide) rfl rfl b2029df
  have tail := s2.still.trans s3.still
  have w : Flow r (k+8) (k+9) (StackPart (reg (stage r k) 4 - 48)) := by
    refine write.allow fun x hx => ⟨Nat.le_trans cell.lo hx.1,Nat.lt_of_lt_of_le hx.2 (sub8Bound cell)⟩
  have mid := w.trans (.plain tail)
  refine ⟨s3.dest,?_,(s3.regs 12).trans s2.val,?_,?_,?_,
    ioWords (f.words.above (.plain s0.below)) mid,fd.move tail.frame,
    front.trans (ioWiden mid (iovLe a).2.2)⟩
  · rw [cc,fc,cmpSpec_ja]
    change decide (16 < (reg (stage r (k+10)) 1).toNat) = _
    rw [s2.other 1 (by decide),regs,s0.other 1 (by decide),f.regs 1 (by decide) (by decide)]
  · rw [s3.regs,s2.other 4 (by decide),regs,s0.val,f.pos]
    rfl
  · rw [s3.regs,s2.other 5 (by decide),regs,s0.other 5 (by decide),f.bp]
  · intro j j4 j5 j12
    rw [s3.regs,s2.other j j12,regs,s0.other j j4,f.regs j j4 j5]

theorem sysWritev_return {v : Word} (o : Ordinary r) (h : Reached r k root 0x202a9f)
    (s : reg (stage r k) 4 = iovSp r entry)
    (saved : Words (r.state k).cpu.external (reg (stage r entry) 4 - 48) (readStack r entry ret).tail)
    (low : ret.toNat < 2^32) (ax : reg (stage r k) 12 = v)
    (flow : Flow r entry k P) :
    SyscallResult r entry (k+9) root ret (reg (stage r entry) 4) v P := by
  have b : Changed r k root 0x202aa2 0 (reg (stage r k) 12) :=
    mov64RRStep o h 0x4c 0xe0 (by decide) rfl b202a9f
  have a : Changed r (k+1) root 0x202aa9 4 (reg (stage r (k+1)) 4 + 264) :=
    ioAdd32 o b.dest 264 b202aa2
  have pos : reg (stage r (k+2)) 4 = reg (stage r entry) 4 - 48 := by
    rw [a.val,b.other 4 (by decide),s,iovSp,BitVec.sub_add_cancel]
  have tail := b.still.trans a.still
  have done := ioRestore o a.dest pos (saved.above (.plain tail.frame)) low b202aa9 b202aaa b202aac
    b202aae b202ab0 b202ab2 b202ab3
  rw [a.other 0 (by decide),b.val,ax] at done
  exact ioRebase done (flow.trans (.plain tail))

theorem sysWritev_einval (o : Ordinary r) (a : Entering r k root 0x2029c0 ret 7)
    (many : 16 < (reg (stage r k) 1).toNat) :
    SyscallResult r k (k+21) root ret (reg (stage r k) 4) 0xffffffffffffffea (StackPart (reg (stage r k) 4)) := by
  have f := sysWritev_prefix o a
  have s := cond32 o f.dest 7 0xb6 true (f.many.trans (decide_eq_true many)) b2029e3 (by decide)
  exact sysWritev_return o s.dest ((s.regs 4).trans f.ptr) (f.image.above (.plain s.below)) a.low
    ((s.regs 12).trans f.err) (f.flow.trans (.plain s.still))

theorem sysWritev_to_copy (o : Ordinary r) (a : Entering r k root 0x2029c0 ret 7)
    (di : reg (stage r k) 7 = Roles.procAddr who) (dx : reg (stage r k) 2 = buf)
    (cnt : reg (stage r k) 1 = num n) (cap : n ≤ 16)
    (room : Space (r.state k).cpu.external (iovSp r k) 12) :
    IovCopy r k (k+17) root 0x2029ff ret buf who n := by
  have f := sysWritev_prefix o a
  have le : (reg (stage r k) 1).toNat ≤ 16 := by
    rw [cnt,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact cap
  have s0 := cond32 o f.dest 7 0xb6 false (f.many.trans (decide_eq_false (Nat.not_lt.mpr le))) b2029e3 (by decide)
  have s1 : Changed r (k+12) root 0x2029ec 3 (reg (stage r (k+12)) 1) :=
    mov64RRStep o s0.dest 0x48 0xcb (by decide) rfl b2029e9
  have s2 : Changed r (k+13) root 0x2029ef 15 (reg (stage r (k+13)) 7) :=
    mov64RRStep o s1.dest 0x49 0xff (by decide) rfl b2029ec
  have s3 := iovScale o s2.dest b2029ef
  have s4 : Changed r (k+15) root 0x2029fa 6 (reg (stage r (k+15)) 5 + 0xfffffffffffffed0) :=
    lea64Step o s3.dest 0x48 (by decide) 6 (.base 5 (.d32 0xfffffed0)) (by decide) rfl rfl b2029f3
  have st : Still r (k+11) (k+16) :=
    (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans s4.still
  have ptr : reg (stage r (k+16)) 4 = iovSp r k := by
    rw [s4.other 4 (by decide),s3.other 4 (by decide),s2.other 4 (by decide),s1.other 4 (by decide),s0.regs,f.ptr]
  have front := f.flow.trans (.plain st)
  have avail := flowSpace front room
  have step : Pushed r (k+16) root 0x205970 (iovSp r k - 8) 0x2029ff :=
    call o s4.dest (by rw [ptr]) avail.fst 0x2f71 b2029fa (by decide)
  obtain ⟨l0,l1,l2⟩ := iovLe a
  have after : Flow r (k+11) (k+17) (StackPart (reg (stage r k) 4 - 48 - 8)) :=
    (Flow.plain st).trans (Flow.push step (Nat.le_trans (sub8Bound avail.fst) l0))
  have fd := flowContains after f.fd (fun j hj hit => by
    have hi := f.fd.hi
    have eq := small_add (a := reg (stage r k) 4 - 48 - 8) (i := j) (by omega)
    have := hit.2
    omega)
  have di' : reg (stage r (k+13)) 7 = Roles.procAddr who := by
    rw [s1.other 7 (by decide),s0.regs,f.keep 7 (by decide) (by decide) (by decide),di]
  have cnt' : reg (stage r (k+12)) 1 = num n := by
    rw [s0.regs,f.keep 1 (by decide) (by decide) (by decide),cnt]
  have bp : reg (stage r (k+15)) 5 = reg (stage r k) 4 - 8 := by
    rw [s3.other 5 (by decide),s2.other 5 (by decide),s1.other 5 (by decide),s0.regs,f.bp]
  refine ⟨⟨step.dest,step.ptr,step.keep avail.fst,step.top,?_,?_,?_,?_⟩,avail.rest.move (fun _ c => step.keep c),
    ioWords f.image (ioWiden after l1),?_,?_,?_,fd,f.flow.trans (ioWiden after (Nat.le_trans l1 l2))⟩
  · rw [step.regs 7 (by decide),s4.other 7 (by decide),s3.other 7 (by decide),s2.other 7 (by decide),di']
  · rw [step.regs 6 (by decide),s4.val,bp,iovSp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  · rw [step.regs 2 (by decide),s4.other 2 (by decide),s3.other 2 (by decide),s2.other 2 (by decide),
        s1.other 2 (by decide),s0.regs,f.keep 2 (by decide) (by decide) (by decide),dx]
  · rw [step.regs 1 (by decide),s4.other 1 (by decide),s3.val,s2.other 1 (by decide),s1.other 1 (by decide),cnt']
    apply BitVec.eq_of_toNat_eq
    unfold num
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega : n < 2^64)]
  · rw [step.regs 15 (by decide),s4.other 15 (by decide),s3.other 15 (by decide),s2.val,di']
  · rw [step.regs 3 (by decide),s4.other 3 (by decide),s3.other 3 (by decide),s2.other 3 (by decide),s1.val,cnt']
  · rw [step.regs 5 (by decide),s4.other 5 (by decide),bp]

theorem sysReadv_zero (o : Ordinary r) (a : Entering r k root 0x2028c0 ret 7)
    (di : reg (stage r k) 7 = Roles.procAddr who) (cnt : reg (stage r k) 1 = 0)
    (room : Space (r.state k).cpu.external (iovSp r k) 12) :
    SyscallResult r k (k+64) root ret (reg (stage r k) 4) 0 (StackPart (reg (stage r k) 4)) := by
  have f := sysReadv_to_copy o a di rfl (n := 0) cnt (by decide) room
  obtain ⟨back,ans,fl⟩ := Transfer.copyFromZero o f.arg (by decide) f.space
  have s0 : Changed r (k+49) root 0x202906 12 0xfffffffffffffff2 :=
    mov64Imm32Step o back.dest 0x49 0xc4 (by decide) rfl rfl 0xfffffff2 b2028ff
  obtain ⟨s1,z,_⟩ := test64SelfStep o s0.dest 0x48 0xc0 (by decide) rfl rfl b202906
  have no : cc (stage r (k+51)) 5 = false := by
    rw [cc,condHolds_5,←condHolds_4,←cc,z]
    change (!(decide (reg (stage r (k+50)) 0 = 0))) = false
    rw [s0.other 0 (by decide),ans]
    decide
  have s2 := cond32 o s1.dest 5 0x90 false no b202909 (by decide)
  obtain ⟨s3,z3,_⟩ := test64SelfStep o s2.dest 0x48 0xdb (by decide) rfl rfl b20290f
  have c : cc (stage r (k+53)) 4 = true := by
    rw [z3]
    change decide (reg (stage r (k+52)) 3 = 0) = true
    rw [s2.regs,s1.regs,s0.other 3 (by decide),back.keep 3 (by decide) (by decide),f.count]
    decide
  have s4 := cond32 o s3.dest 4 0x84 true c b202912 (by decide)
  have s5 : Changed r (k+54) root 0x20299f 12 0 :=
    xor32SelfRexStep o s4.dest 0x45 0xe4 (by decide) rfl rfl b20299c
  have tail : Still r (k+49) (k+55) :=
    ((s0.still.trans s1.still).trans (s2.still.trans s3.still)).trans (s4.still.trans s5.still)
  have p := back.ptr
  rw [BitVec.sub_add_cancel] at p
  obtain ⟨l0,l1,l2⟩ := iovLe a
  have mid := (ioWiden fl (Nat.le_trans (sub8_le room.fst l0) l1)).trans (.plain tail)
  refine sysReadv_return o s5.dest ?_ (ioWords f.image mid) a.low s5.val (f.flow.trans (ioWiden mid l2))
  rw [s5.other 4 (by decide),s4.regs,s3.regs,s2.regs,s1.regs,s0.other 4 (by decide),p]

theorem sysWritev_zero (o : Ordinary r) (a : Entering r k root 0x2029c0 ret 7)
    (di : reg (stage r k) 7 = Roles.procAddr who) (cnt : reg (stage r k) 1 = 0)
    (room : Space (r.state k).cpu.external (iovSp r k) 12) :
    SyscallResult r k (k+64) root ret (reg (stage r k) 4) 0 (StackPart (reg (stage r k) 4)) := by
  have f := sysWritev_to_copy o a di rfl (n := 0) cnt (by decide) room
  obtain ⟨back,ans,fl⟩ := Transfer.copyFromZero o f.arg (by decide) f.space
  have s0 : Changed r (k+49) root 0x202a06 12 0xfffffffffffffff2 :=
    mov64Imm32Step o back.dest 0x49 0xc4 (by decide) rfl rfl 0xfffffff2 b2029ff
  obtain ⟨s1,z,_⟩ := test64SelfStep o s0.dest 0x48 0xc0 (by decide) rfl rfl b202a06
  have no : cc (stage r (k+51)) 5 = false := by
    rw [cc,condHolds_5,←condHolds_4,←cc,z]
    change (!(decide (reg (stage r (k+50)) 0 = 0))) = false
    rw [s0.other 0 (by decide),ans]
    decide
  have s2 := cond32 o s1.dest 5 0x90 false no b202a09 (by decide)
  obtain ⟨s3,z3,_⟩ := test64SelfStep o s2.dest 0x48 0xdb (by decide) rfl rfl b202a0f
  have c : cc (stage r (k+53)) 4 = true := by
    rw [z3]
    change decide (reg (stage r (k+52)) 3 = 0) = true
    rw [s2.regs,s1.regs,s0.other 3 (by decide),back.keep 3 (by decide) (by decide),f.count]
    decide
  have s4 := cond32 o s3.dest 4 0x84 true c b202a12 (by decide)
  have s5 : Changed r (k+54) root 0x202a9f 12 0 :=
    xor32SelfRexStep o s4.dest 0x45 0xe4 (by decide) rfl rfl b202a9c
  have tail : Still r (k+49) (k+55) :=
    ((s0.still.trans s1.still).trans (s2.still.trans s3.still)).trans (s4.still.trans s5.still)
  have p := back.ptr
  rw [BitVec.sub_add_cancel] at p
  obtain ⟨l0,l1,l2⟩ := iovLe a
  have mid := (ioWiden fl (Nat.le_trans (sub8_le room.fst l0) l1)).trans (.plain tail)
  refine sysWritev_return o s5.dest ?_ (ioWords f.image mid) a.low s5.val (f.flow.trans (ioWiden mid l2))
  rw [s5.other 4 (by decide),s4.regs,s3.regs,s2.regs,s1.regs,s0.other 4 (by decide),p]

open Startup Startup.Window
variable {d : Harness.Pipe} {wr : Bool} {asked ans : Word} {t u len : Nat}
variable {evt : Pipes.Transfer} {live : Present}

def iovRA (wr : Bool) : Word := site wr 0x202943 0x202a43

structure SysIoStep (r : KernelRun) (k n t u : Nat) (root : Word)
    (d : Harness.Pipe) (wr : Bool) (buf asked ans : Word) (evt : Pipes.Transfer) : Prop where
  call : Syscall r (k+n) root (iovRA wr) d wr buf asked
  receipt : Pipes.Receipt r k n t u root (iovRA wr) ans d evt

theorem sysIoStep_exact (o : Ordinary r) (s : SysIoStep r k n t u root d wr buf asked ans evt) :
    Restored r (k+n) (k+u) root (iovRA wr) ans ∧ Pipes.Window r k u d ∧
    n ≤ t ∧ t < u ∧ ∀ i, n ≤ i → i < u →
      Pipes.Changes r k i (if i = t then evt else .idle) ∧ NoIssue r (k+i) := by
  have cert := s.receipt.single o
  exact ⟨s.receipt.returned,s.receipt.next,cert.event.order,cert.tail.order,
    fun _ lo hi => ⟨cert.changes lo hi,cert.quiet lo hi⟩⟩

theorem sysIoStep_stop {ticks : Nat}
    (h : Syscall r (k+n) root (iovRA wr) d wr buf asked) (o : Ordinary r)
    (w : Pipes.Window r k n d) (route : decision r (k+n) d wr asked = .stop ticks ans) :
    SysIoStep r k n (n+(ticks-1)) (n+ticks) root d wr buf asked ans .idle :=
  ⟨h,h.silent o w route⟩

def iovAdvance (total ask v : Word) : Bool × Word :=
  if v = parked ∨ v.msb = true then (false, if total = 0 then v else total)
  else (decide (ask.toNat ≤ v.toNat), total + v)

theorem iovAdvance_error {total : Word} (bad : ans = parked ∨ ans.msb = true) :
    iovAdvance total asked ans = (false, if total = 0 then ans else total) := by
  unfold iovAdvance
  rw [ite_eq_left bad]

abbrev IoJournal := List (Nat × Pipes.Transfer)

def iovEvent (i : Nat) : IoJournal → Pipes.Transfer
  | [] => .idle
  | (t,e)::rest => if i < t then .idle else if i = t then e else iovEvent i rest

inductive IovRun (r : KernelRun) (k : Nat) (root : Word) (d : Harness.Pipe) (wr : Bool) :
    Nat → List (Word × Word) → Word → Nat → Word → IoJournal → Prop where
  | done {n u total} (gap : Pipes.Waits r k n u) :
      IovRun r k root d wr n [] total u total []
  | stop {n m t l u buf ask rest total v e}
      (front : Pipes.Waits r k n m) (step : SysIoStep r k m t l root d wr buf ask v e)
      (endNow : (iovAdvance total ask v).1 = false) (tail : Pipes.Waits r k l u) :
      IovRun r k root d wr n ((buf,ask)::rest) total u (iovAdvance total ask v).2 [(t,e)]
  | more {n m t l u buf ask rest total v e answer log}
      (front : Pipes.Waits r k n m) (step : SysIoStep r k m t l root d wr buf ask v e)
      (advance : (iovAdvance total ask v).1 = true)
      (tail : IovRun r k root d wr l rest (iovAdvance total ask v).2 u answer log) :
      IovRun r k root d wr n ((buf,ask)::rest) total u answer ((t,e)::log)

def IovExact (r : KernelRun) (k n u : Nat) (log : IoJournal) : Prop :=
  (∀ i, i < n → iovEvent i log = .idle) ∧
  ∀ i, n ≤ i → i < u → Pipes.Changes r k i (iovEvent i log) ∧ NoIssue r (k+i)

private theorem iovIdle (h : Pipes.Waits r k n u) : IovExact r k n u [] :=
  ⟨fun _ _ => rfl,fun i lo hi => ⟨(h.idle i lo hi).changes,h.quiet i lo hi⟩⟩

private theorem iovPrepend {m : Nat} {log : IoJournal} (o : Ordinary r) (front : Pipes.Waits r k n m)
    (step : SysIoStep r k m t l root d wr buf asked ans evt)
    (tail : IovExact r k l u log) : IovExact r k n u ((t,evt)::log) := by
  obtain ⟨_,_,mt,tl,exactStep⟩ := sysIoStep_exact o step
  have nm := front.order
  constructor
  · intro i hi; rw [iovEvent,ite_eq_left (by omega)]
  intro i lo hi
  by_cases lt : i < m
  · rw [iovEvent,ite_eq_left (by omega)]
    exact ⟨(front.idle i lo lt).changes,front.quiet i lo lt⟩
  by_cases before : i < l
  · obtain ⟨changes,no⟩ := exactStep i (by omega) before
    by_cases pre : i < t
    · rw [iovEvent,ite_eq_left pre]
      rw [ite_eq_right (by omega)] at changes
      exact ⟨changes,no⟩
    by_cases eq : i = t
    · rw [iovEvent,ite_eq_right pre,ite_eq_left eq]
      rw [ite_eq_left eq] at changes
      exact ⟨changes,no⟩
    · rw [iovEvent,ite_eq_right pre,ite_eq_right eq]
      have idle := (step.receipt.single o).tail.idle i (by omega) before
      rw [tail.1 i before]
      exact ⟨idle.changes,no⟩
  · rw [iovEvent,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact tail.2 i (by omega) hi

theorem sysRwv_journal {items : List (Word × Word)} {total : Word} {log : IoJournal}
    (o : Ordinary r) (run : IovRun r k root d wr n items total u ans log) :
    IovExact r k n u log ∧ log.length ≤ items.length := by
  induction run with
  | done gap => exact ⟨iovIdle gap,Nat.le_refl _⟩
  | stop front step _ tail =>
    exact ⟨iovPrepend o front step (iovIdle tail),Nat.succ_le_succ (Nat.zero_le _)⟩
  | more front step _ _ ih =>
    exact ⟨iovPrepend o front step ih.1,Nat.succ_le_succ ih.2⟩

def iovHead (wr : Bool) := site wr 0x202930 0x202a30

private theorem iovCallStep (o : Ordinary r)
    (h : Reached r k root (iovHead wr+4+3+3+4))
    (ptr : reg (stage r k) 4 = sp) (room : Cell (r.state k).cpu.external (sp-8)) :
    Pushed r k root (sysPC wr) (sp-8) (iovRA wr) := by
  cases wr with
  | false =>
    have entry : Reached r k root 0x20293e := h
    exact call o entry (by rw [ptr]) room 0xfffffbdd b20293e (by decide)
  | true =>
    have entry : Reached r k root 0x202a3e := h
    exact call o entry (by rw [ptr]) room 0xfffffcdd b202a3e (by decide)

theorem sysRwv_invoke (o : Ordinary r) (h : Reached r (k+n) root (iovHead wr))
    (proc : reg (stage r (k+n)) 15 = Pipes.process d wr)
    (wire : Mapped (r.state (k+n)).cpu.external d wr)
    (win : Pipes.Window r k n d)
    (base : Contains (r.state (k+n)).cpu.external (reg (stage r (k+n)) 14 + 0xfffffffffffffff8) buf)
    (size : Contains (r.state (k+n)).cpu.external (reg (stage r (k+n)) 14) asked)
    (fd : Contains (r.state (k+n)).cpu.external (reg (stage r (k+n)) 5 + 0xffffffffffffffd0)
      (num (Pipes.fd d wr).val))
    (avail : Space (r.state (k+n)).cpu.external (reg (stage r (k+n)) 4) (12+pushes wr+1)) :
    Syscall r (k+(n+5)) root (iovRA wr) d wr buf asked ∧
    Pipes.Window r k (n+5) d ∧ Pipes.Waits r k n (n+5) ∧
    Flow r (k+n) (k+(n+5)) (StackPart (reg (stage r (k+n)) 4)) ∧
    reg (stage r (k+(n+5))) 4 = reg (stage r (k+n)) 4 - 8 ∧
    ∀ j, callee j → j ≠ 4 → reg (stage r (k+(n+5))) j = reg (stage r (k+n)) j := by
  let v := k+n
  let pc := iovHead wr
  have s0 : Changed r v root (pc+4) 2 (memLoad (r.state v).cpu.external
      (reg (stage r v) 14 + 0xfffffffffffffff8) 64) :=
    Dispatch.load64Step o h 0x49 (by decide) 2 (.base 14 (.d8 0xf8)) (by decide) rfl rfl
      (by cases wr; exact b202930; exact b202a30) rfl base.writable.toBacked
  have ad1 : (AddrMode.base 14 .none).addr (stage r (v+1)) (pc+4+3) = reg (stage r v) 14 := by
    change reg (stage r (v+1)) 14 + 0#64 = _
    rw [BitVec.add_zero,s0.other 14 (by decide)]
  have sz := size.move s0.below
  have s1 : Changed r (v+1) root (pc+4+3) 1 (memLoad (r.state (v+1)).cpu.external (reg (stage r v) 14) 64) :=
    Dispatch.load64Step o s0.dest 0x49 (by decide) 1 (.base 14 .none) (by decide) rfl rfl
      (by cases wr; exact b202934; exact b202a34) ad1 sz.writable.toBacked
  have s2 : Changed r (v+2) root (pc+4+3+3) 7 (reg (stage r (v+2)) 15) :=
    mov64RRStep o s1.dest 0x4c 0xff (by decide) rfl (by cases wr; exact b202937; exact b202a37)
  have st := (s0.still.trans s1.still).trans s2.still
  have ad3 : (AddrMode.base 5 (.d8 0xd0)).addr (stage r (v+3)) (pc+4+3+3+4) =
      reg (stage r v) 5 + 0xffffffffffffffd0 := by
    change reg (stage r (v+3)) 5 + 0xffffffffffffffd0 = _
    rw [s2.other 5 (by decide),s1.other 5 (by decide),s0.other 5 (by decide)]
  have handle := fd.move st.frame
  have s3 : Changed r (v+3) root (pc+4+3+3+4) 6
      (memLoad (r.state (v+3)).cpu.external (reg (stage r v) 5 + 0xffffffffffffffd0) 64) :=
    Dispatch.load64Step o s2.dest 0x48 (by decide) 6 (.base 5 (.d8 0xd0)) (by decide) rfl rfl
      (by cases wr; exact b20293a; exact b202a3a) ad3 handle.writable.toBacked
  have st4 := st.trans s3.still
  have ptr : reg (stage r (v+4)) 4 = reg (stage r v) 4 := by
    rw [s3.other 4 (by decide),s2.other 4 (by decide),s1.other 4 (by decide),s0.other 4 (by decide)]
  have room := avail.move (fun _ c => c.transport st4.frame)
  have c := iovCallStep (wr := wr) o s3.dest ptr room.fst
  have fl : Flow r (k+n) (k+(n+5)) (StackPart (reg (stage r v) 4)) :=
    (Flow.plain st4).trans (Flow.push c (sub8Bound room.fst))
  have mask : Flow r (k+n) (k+(n+5)) (Dispatch.DispatchMask (reg (stage r v) 4) (Pipes.actor d wr)) :=
    fl.allow fun _ => Or.inl
  have enter : Entering r (v+5) root (sysPC wr) (iovRA wr) (12+pushes wr) :=
    ⟨c.dest,Stack.start (by rw [c.ptr]; exact room.rest.move (fun _ x => c.keep x))
      (by rw [c.ptr]; exact ⟨c.keep room.fst,c.top⟩),by cases wr <;> decide⟩
  have build : Syscall r (v+5) root (iovRA wr) d wr buf asked := by
    refine ⟨enter,Dispatch.flowMapped mask wire,?_,?_,?_,?_⟩
    · rw [c.regs 7 (by decide),s3.other 7 (by decide),s2.val,s1.other 15 (by decide),s0.other 15 (by decide)]
      exact proc
    · rw [c.regs 6 (by decide),s3.val]; exact handle.value
    · rw [c.regs 2 (by decide),s3.other 2 (by decide),s2.other 2 (by decide),s1.other 2 (by decide),s0.val]
      exact base.value
    · rw [c.regs 1 (by decide),s3.other 1 (by decide),s2.other 1 (by decide),s1.val]; exact sz.value
  refine ⟨build,Dispatch.flowWindow mask win,Dispatch.flowWaits mask win.frames,fl,c.ptr,?_⟩
  change ∀ j, callee j → j ≠ 4 → reg (stage r (v+5)) j = reg (stage r v) j
  · intro j hj ne
    have h1 : j ≠ 1 := by intro e; subst j; exact absurd hj (by decide)
    have h2 : j ≠ 2 := by intro e; subst j; exact absurd hj (by decide)
    have h6 : j ≠ 6 := by intro e; subst j; exact absurd hj (by decide)
    have h7 : j ≠ 7 := by intro e; subst j; exact absurd hj (by decide)
    rw [c.regs j ne,s3.other j h6,s2.other j h7,s1.other j h1,s0.other j h2]

private theorem iovNop (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x66, 0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]) :
    Retained r k root (p + 14) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .sib 0 (some 0) 0 (.d32 0)
  have hbytes : encodeNopM [0x66, 0x66, 0x66, 0x66, 0x66, 0x2e] am = [0x66, 0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] := by
    decide
  have hlen : nopMemLen [0x66, 0x66, 0x66, 0x66, 0x66, 0x2e] am = 14 := by decide
  obtain ⟨t, step, e⟩ := plain h (p + 14)
    (nop_m_effect_step p [0x66, 0x66, 0x66, 0x66, 0x66, 0x2e] (by decide) (by decide) am (by decide) (by decide) (by decide))
    (nop_m_effect_exact p [0x66, 0x66, 0x66, 0x66, 0x66, 0x2e] (by decide) (by decide) am (by decide) (by decide) (by decide))
    h.pc (hbytes ▸ part) (by rw [hlen]; rfl) rfl
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl)

structure IovCursor (r : KernelRun) (k l : Nat) (root ret buf : Word) (who : Fin 16)
    (wr : Bool) (n index : Nat) (total : Word) : Prop where
  dest : Reached r l root (iovHead wr)
  proc : reg (stage r l) 15 = Roles.procAddr who
  bp : reg (stage r l) 5 = reg (stage r k) 4 - 8
  ptr : reg (stage r l) 4 = iovSp r k
  field : reg (stage r l) 14 = iovSp r k + num (16*index+8)
  count : reg (stage r l) 3 = num (n-index)
  sum : reg (stage r l) 13 = total
  fd : Contains (r.state l).cpu.external (reg (stage r k) 4 - 48 - 8) (reg (stage r k) 6)
  image : Words (r.state l).cpu.external (reg (stage r k) 4 - 48) (readStack r k ret).tail
  input : StackCopy.InputArray r k l (iovSp r k) buf who (n*16)
  left : index < n
  cap : n ≤ 16

def iovEntry (wr : Bool) := site wr 0x2028c0 0x2029c0
def iovCopied (wr : Bool) := site wr 0x2028ff 0x2029ff

theorem sysRwv_start (o : Ordinary r) (a : Entering r k root (iovEntry wr) ret 7)
    (di : reg (stage r k) 7 = Roles.procAddr who) (dx : reg (stage r k) 2 = buf)
    (cnt : reg (stage r k) 1 = num n) (pos : 0 < n) (cap : n ≤ 16)
    (room : Space (r.state k).cpu.external (iovSp r k) 12)
    (ctx : Transfer.CopyContext r k root who live buf (n*16))
    (area : StackCopy.LocalBuffer (r.state k).cpu.external (iovSp r k) (n*16)) :
    ∃ l, IovCursor r k l root ret buf who wr n 0 0 ∧ Flow r k l (StackPart (reg (stage r k) 4)) := by
  have f : IovCopy r k (k+17) root (iovCopied wr) ret buf who n := by
    cases wr
    · exact sysReadv_to_copy o a di dx cnt cap room
    · exact sysWritev_to_copy o a di dx cnt cap room
  have hi := a.stack.words.first.hi
  have endAt : (iovSp r k).toNat + n*16 ≤ (reg (stage r k) 4 - 48 - 8).toNat := by
    have lo := a.stack.words.first.lo
    unfold iovSp
    simp only [BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl,
      show (8 : Word).toNat = 8 from rfl,show (264 : Word).toNat = 264 from rfl]
    omega
  obtain ⟨back,input,fl⟩ := StackCopy.copyArray o f.arg (by cases wr <;> decide) f.space ctx (by omega)
    (by unfold Harness.chunkMax; omega) area f.flow (by omega) endAt
  let j := k+17+Transfer.copyCost buf (n*16)
  let pc := iovCopied wr
  have s0 : Changed r j root (pc+7) 12 0xfffffffffffffff2 :=
    mov64Imm32Step o back.dest 0x49 0xc4 (by decide) rfl rfl 0xfffffff2 (by cases wr; exact b2028ff; exact b2029ff)
  obtain ⟨s1,z,_⟩ := test64SelfStep o s0.dest 0x48 0xc0 (by decide) rfl rfl (by cases wr; exact b202906; exact b202a06)
  have no : cc (stage r (j+2)) 5 = false := by
    rw [cc,condHolds_5,←condHolds_4,←cc,z]
    change (!(decide (reg (stage r (j+1)) 0 = 0))) = false
    rw [s0.other 0 (by decide),back.answer]
    decide
  have s2 : Retained r (j+2) root (pc+7+3+6) := cond32 o s1.dest 5 0x90 false no
    (by cases wr; exact b202909; exact b202a09) (by cases wr <;> decide)
  obtain ⟨s3,z3,_⟩ := test64SelfStep o s2.dest 0x48 0xdb (by decide) rfl rfl (by cases wr; exact b20290f; exact b202a0f)
  have c : cc (stage r (j+4)) 4 = false := by
    rw [z3]
    change decide (reg (stage r (j+3)) 3 = 0) = false
    rw [s2.regs,s1.regs,s0.other 3 (by decide),back.saved 3 (by decide) (by decide),f.count]
    apply decide_eq_false
    intro e
    have := congrArg BitVec.toNat e
    rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
    exact (Nat.ne_of_gt pos) this
  have s4 : Retained r (j+4) root (pc+7+3+6+3+6) := cond32 o s3.dest 4 0x84 false c
    (by cases wr; exact b202912; exact b202a12) (by cases wr <;> decide)
  have s5 : Changed r (j+5) root (pc+7+3+6+3+6+7) 14 (reg (stage r (j+5)) 5 + 0xfffffffffffffed8) :=
    lea64Step o s4.dest 0x4c (by decide) 6 (.base 5 (.d32 0xfffffed8)) (by decide) rfl rfl
      (by cases wr; exact b202918; exact b202a18)
  have s6 : Changed r (j+6) root (pc+7+3+6+3+6+7+3) 13 0 :=
    xor32SelfRexStep o s5.dest 0x45 0xed (by decide) rfl rfl (by cases wr; exact b20291f; exact b202a1f)
  have s7 := iovNop o s6.dest (by cases wr; exact b202922; exact b202a22)
  have st : Still r j (j+8) := (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans
    ((s4.still.trans s5.still).trans (s6.still.trans s7.still))
  have mid := fl.trans (.plain st)
  obtain ⟨_,l1,l2⟩ := iovLe a
  have fd := flowContains mid f.fd (fun i lt hit => by
    have := f.fd.hi
    have eq := small_add (a := reg (stage r k) 4 - 48 - 8) (i := i) (by omega)
    have := hit.2
    omega)
  have dest : Reached r (j+8) root (iovHead wr) := by cases wr <;> exact s7.dest
  have bp : reg (stage r (j+5)) 5 = reg (stage r k) 4 - 8 := by
    rw [s4.regs,s3.regs,s2.regs,s1.regs,s0.other 5 (by decide),back.saved 5 (by decide) (by decide),f.bp]
  refine ⟨j+8,⟨dest,?_,?_,?_,?_,?_,?_,fd,ioWords f.image (ioWiden mid l1),
    input.keep (P := fun _ => False) (Flow.plain st) (fun _ _ => id),pos,cap⟩,f.flow.trans (ioWiden mid (Nat.le_trans l1 l2))⟩
  · rw [s7.regs,s6.other 15 (by decide),s5.other 15 (by decide),s4.regs,s3.regs,s2.regs,s1.regs,
        s0.other 15 (by decide),back.saved 15 (by decide) (by decide),f.proc]
  · rw [s7.regs,s6.other 5 (by decide),s5.other 5 (by decide),bp]
  · rw [s7.regs,s6.other 4 (by decide),s5.other 4 (by decide),s4.regs,s3.regs,s2.regs,s1.regs,
        s0.other 4 (by decide),back.ptr,f.arg.ptr,BitVec.sub_add_cancel]
  · rw [s7.regs,s6.other 14 (by decide),s5.val,bp,iovSp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  · rw [s7.regs,s6.other 3 (by decide),s5.other 3 (by decide),s4.regs,s3.regs,s2.regs,s1.regs,
        s0.other 3 (by decide),back.saved 3 (by decide) (by decide),f.count]
    rfl
  · rw [s7.regs,s6.val]

private theorem iovAdd (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0x49,0x01,0xc5]) :
    Changed r k root (p+3) 13 (reg (stage r k) 13 + reg (stage r k) 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+3)
    (add_r64_r64_effect_step p 0x49 0xc5 (by decide) rfl)
    (add_r64_r64_effect_exact p 0x49 0xc5 (by decide) rfl) h.pc bs rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.flags,.rip]; simp; exact ne) rfl

private theorem iovDouble (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0x01,0xc9]) :
    Changed r k root (p+2) 1 ((lo (stage r k) 1 + lo (stage r k) 1).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+2)
    (add_r32_r32_effect_step p 0xc9 rfl)
    (add_r32_r32_effect_exact p 0xc9 rfl) h.pc bs rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem iovCmovnz (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0x49,0x0f,0x45,0xc5]) :
    Changed r k root (p+4) 0 (if cc (stage r k) 5 then reg (stage r k) 13 else reg (stage r k) 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+4)
    (cmov_r64_r64_effect_step p 5 0x49 (by decide) 0xc5 rfl (cc (stage r k) 5))
    (cmov_r64_r64_effect_exact p 5 0x49 (by decide) 0xc5 rfl (cc (stage r k) 5)) ⟨h.pc,rfl⟩ bs rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem iovCmovz (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0x4d,0x0f,0x44,0xe5]) :
    Changed r k root (p+4) 12 (if cc (stage r k) 4 then reg (stage r k) 13 else reg (stage r k) 12) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+4)
    (cmov_r64_r64_effect_step p 4 0x4d (by decide) 0xe5 rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact p 4 0x4d (by decide) 0xe5 rfl (cc (stage r k) 4)) ⟨h.pc,rfl⟩ bs rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem iovDec (o : Ordinary r) (h : Reached r k root p) (bs : Slice p [0x48,0xff,0xcb]) :
    Changed r k root (p+3) 3 (reg (stage r k) 3 - 1) ∧
    flags (stage r (k+1)) = (decSpec (flags (stage r k)) (reg (stage r k) 3)).2 := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+3)
    (dec_r64_effect_step p 0x48 0xcb (by decide) rfl rfl)
    (dec_r64_effect_exact p 0x48 0xcb (by decide) rfl rfl) h.pc bs rfl rfl
  refine ⟨Fetched.change step o e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

private theorem iovSetb (o : Ordinary r) (h : Reached r k root p) (bs : Slice p [0x0f,0x92,0xc1]) :
    Changed r k root (p+3) 1 (mergeGPR 8 (if cc (stage r k) 2 then 1#8 else 0#8) (reg (stage r k) 1)) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+3)
    (setcc_r8_effect_step p 2 0xc1 rfl (by decide) (cc (stage r k) 2))
    (setcc_r8_effect_exact p 2 0xc1 rfl (by decide) (cc (stage r k) 2)) ⟨h.pc,rfl⟩ bs rfl rfl
  refine ⟨Fetched.change step o e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact e.agrees.agree .flags (by change Component.flags ∉ [Component.reg 1,.rip]; simp) rfl

private theorem iovDl (x : Word) (b : Bool) :
    (mergeGPR 8 (if b then 1#8 else 0#8) x).setWidth 8 = if b then 1#8 else 0#8 := by
  have h := X86Proofs.Refine.setWidth_mergeGPR (k := 8) (n := 8) (if b then 1#8 else 0#8) x (by decide) (by decide)
  rwa [BitVec.setWidth_eq] at h

def iovExit (wr : Bool) := site wr 0x20299f 0x202a9f

structure IovNext (r : KernelRun) (k l : Nat) (root : Word) (wr go : Bool) (total : Word) : Prop where
  still : Still r k l
  dest : Reached r l root (if go then iovHead wr else iovExit wr)
  result : reg (stage r l) (if go then 13 else 12) = total
  preserved : ∀ j, j = 4 ∨ j = 5 ∨ j = 15 → reg (stage r l) j = reg (stage r k) j
  more : go = true → reg (stage r l) 14 = reg (stage r k) 14 + 16 ∧
    reg (stage r l) 3 = reg (stage r k) 3 - 1

private theorem IovNext.pre {go : Bool} {total : Word} (h : IovNext r l u root wr go total)
    (st : Still r k l)
    (pres : ∀ j, j = 4 ∨ j = 5 ∨ j = 15 → reg (stage r l) j = reg (stage r k) j)
    (more : go = true → reg (stage r l) 14 = reg (stage r k) 14 ∧ reg (stage r l) 3 = reg (stage r k) 3) :
    IovNext r k u root wr go total := by
  refine ⟨st.trans h.still,h.dest,h.result,fun j hj => (h.preserved j hj).trans (pres j hj),?_⟩
  intro eq
  rw [(h.more eq).1,(h.more eq).2,(more eq).1,(more eq).2]
  exact ⟨rfl,rfl⟩

private theorem iovHold {j : BitVec 5} (hj : j = 4 ∨ j = 5 ∨ j = 15) :
    j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3 ∧ j ≠ 12 ∧ j ≠ 13 ∧ j ≠ 14 := by
  rcases hj with rfl | rfl | rfl <;> decide

private theorem iovLastR (o : Ordinary r) (h : Reached r k root 0x202993) :
    IovNext r k (k+3) root false false
      (if lo (stage r k) 1 = 2 then reg (stage r k) 13 else reg (stage r k) 12) := by
  obtain ⟨a,f⟩ := cmp32Imm8Step o h 0xf9 2 rfl rfl b202993
  have b := iovCmovz o a.dest b202996
  have c := jump8 o b.dest 3 b20299a (by decide)
  refine ⟨(a.still.trans b.still).trans c.still,c.dest,?_,?_,by intro eqFalse; contradiction⟩
  · change reg (stage r (k+3)) 12 = _
    rw [c.regs,b.val,cc,f,condHolds_4,cmpSpec_ZF,a.regs,a.regs]
    change (if (lo (stage r k) 1 == 2) then _ else _) = _
    simp only [beq_iff_eq]
  · intro j hj
    rw [c.regs,b.other j (iovHold hj).2.2.2.2.1,a.regs]

private theorem iovBadR (o : Ordinary r) (h : Reached r k root 0x202970) :
    IovNext r k (k+10) root false false
      (if reg (stage r k) 13 = 0 then reg (stage r k) 0 else reg (stage r k) 13) := by
  obtain ⟨a,z,_⟩ := test64SelfStep o h 0x4d 0xed (by decide) rfl rfl b202970
  have b := iovCmovnz o a.dest b202973
  have c : Changed r (k+2) root 0x20297c 1 1 :=
    mov32Imm32Step o b.dest 0xb9 (by unfold MovImmOpcode; decide) 1 b202977
  have d : Changed r (k+3) root 0x20297e 2 0 := xor32SelfStep o c.dest 0xd2 rfl rfl b20297c
  have e : Changed r (k+4) root 0x202981 12 (reg (stage r (k+4)) 0) :=
    mov64RRStep o d.dest 0x49 0xc4 (by decide) rfl b20297e
  obtain ⟨f,z'⟩ := test8SelfStep o e.dest 0xd2 rfl (by decide) (by decide) rfl b202981
  have eq : cc (stage r (k+6)) 4 = true := by
    rw [z']; change decide ((reg (stage r (k+5)) 2).setWidth 8 = 0) = true
    rw [e.other 2 (by decide),d.val]; decide
  have g := cond8 o f.dest 4 14 true eq b202983 (by decide)
  have last := iovLastR o g.dest
  have val : reg (stage r (k+7)) 12 =
      if reg (stage r k) 13 = 0 then reg (stage r k) 0 else reg (stage r k) 13 := by
    rw [g.regs,f.regs,e.val,d.other 0 (by decide),c.other 0 (by decide),b.val,
        cc,condHolds_5,←condHolds_4,←cc,z,a.regs,a.regs]
    change (if !(decide (reg (stage r k) 13 = 0)) then _ else _) = _
    simp
  have ne : lo (stage r (k+7)) 1 ≠ 2 := by
    rw [lo,g.regs,f.regs,e.other 1 (by decide),d.other 1 (by decide),c.val]; decide
  rw [ite_eq_right ne,val] at last
  refine last.pre (((a.still.trans b.still).trans (c.still.trans d.still)).trans
    ((e.still.trans f.still).trans g.still)) ?_ (by intro eqFalse; contradiction)
  intro j hj
  obtain ⟨j0,j1,j2,_,j12,_⟩ := iovHold hj
  rw [g.regs,f.regs,e.other j j12,d.other j j2,c.other j j1,b.other j j0,a.regs]

private theorem iovBumpR (o : Ordinary r) (h : Reached r k root 0x202985) :
    ∃ l, IovNext r k l root false (decide (reg (stage r k) 3 ≠ 1)) (reg (stage r k) 13) := by
  have a : Changed r k root 0x202989 14 (reg (stage r k) 14 + 16) :=
    add64Imm8Step o h 0x49 0xc6 16 (by decide) rfl rfl b202985
  obtain ⟨b,f⟩ := iovDec o a.dest b202989
  have nz : cc (stage r (k+2)) 5 = decide (reg (stage r k) 3 ≠ 1) := by
    rw [cc,condHolds_5,←condHolds_4,f,decSpec_zf,a.other 3 (by decide)]
    simp
    constructor
    · intro e
      exact (BitVec.sub_add_cancel (reg (stage r k) 3#5) 1#64).symm.trans (congrArg (fun x : Word => x + 1#64) e)
    · intro e; rw [e]; rfl
  have c := cond8 o b.dest 5 0xa2 _ nz b20298c (by decide)
  have st : Still r k (k+3) := (a.still.trans b.still).trans c.still
  have pres (j : BitVec 5) (hj : j = 4 ∨ j = 5 ∨ j = 15) :
      reg (stage r (k+3)) j = reg (stage r k) j := by
    obtain ⟨_,_,_,j3,_,_,j14⟩ := iovHold hj
    rw [c.regs,b.other j j3,a.other j j14]
  have pc := c.dest
  by_cases eq : reg (stage r k) 3 = 1
  · rw [decide_eq_false (fun ne => ne eq)] at pc ⊢
    have d : Changed r (k+3) root 0x202993 1 2 :=
      mov32Imm32Step o pc 0xb9 (by unfold MovImmOpcode; decide) 2 b20298e
    have last := iovLastR o d.dest
    have mode : lo (stage r (k+4)) 1 = 2 := by rw [lo,d.val]; rfl
    have sum : reg (stage r (k+4)) 13 = reg (stage r k) 13 := by
      rw [d.other 13 (by decide),c.regs,b.other 13 (by decide),a.other 13 (by decide)]
    rw [ite_eq_left mode,sum] at last
    exact ⟨_,last.pre (st.trans d.still) (fun j hj => (d.other j (iovHold hj).2.1).trans (pres j hj)) (by intro eqFalse; contradiction)⟩
  · rw [decide_eq_true eq] at pc ⊢
    refine ⟨_,st,pc,?_,pres,?_⟩
    · change reg (stage r (k+3)) 13 = _
      rw [c.regs,b.other 13 (by decide),a.other 13 (by decide)]
    · intro
      rw [c.regs,b.other 14 (by decide),a.val,c.regs,b.val,a.other 3 (by decide)]
      exact ⟨rfl,rfl⟩

private theorem iovNormalR (o : Ordinary r) (h : Reached r k root 0x202957)
    (size : Contains (r.state k).cpu.external (reg (stage r k) 14) asked) :
    ∃ l, IovNext r k l root false
      (decide (asked.toNat ≤ (reg (stage r k) 0).toNat) && decide (reg (stage r k) 3 ≠ 1))
      (reg (stage r k) 13 + reg (stage r k) 0) := by
  have a := iovAdd o h b202957
  have b : Changed r (k+1) root 0x20295c 1 0 := xor32SelfStep o a.dest 0xc9 rfl rfl b20295a
  have addr : (AddrMode.base 14 .none).addr (stage r (k+2)) 0x20295f = reg (stage r k) 14 := by
    change reg (stage r (k+2)) 14 + 0#64 = _
    rw [BitVec.add_zero,b.other 14 (by decide),a.other 14 (by decide)]
  have saved := size.move (a.still.trans b.still).frame
  obtain ⟨c,f⟩ := StackCopy.compareRax o b.dest (.base 14 .none) (by decide) rfl rfl b20295c addr saved.writable.toBacked
  rw [saved.value,b.other 0 (by decide),a.other 0 (by decide)] at f
  obtain ⟨d,fd⟩ := iovSetb o c.dest b20295f
  let full := decide (asked.toNat ≤ (reg (stage r k) 0).toNat)
  have ge : cc (stage r (k+4)) 3 = full := by
    rw [cc,fd,f,condHolds_3,Refine.cmpSpec_CF]
    unfold full
    by_cases lt : (reg (stage r k) 0).toNat < asked.toNat
    · rw [decide_eq_true lt,decide_eq_false (Nat.not_le.mpr lt)]; rfl
    · rw [decide_eq_false lt,decide_eq_true (Nat.le_of_not_gt lt)]; rfl
  have e : Changed r (k+4) root 0x202965 2 (mergeGPR 8 (if full then 1#8 else 0#8) (reg (stage r (k+4)) 2)) :=
    setccStep o d.dest 3 0xc2 rfl (by decide) _ ge b202962
  have g := iovDouble o e.dest b202965
  obtain ⟨j,z⟩ := test8SelfStep o g.dest 0xd2 rfl (by decide) (by decide) rfl b202967
  have go : cc (stage r (k+7)) 5 = full := by
    rw [cc,condHolds_5,←condHolds_4,←cc,z]
    change (!(decide ((reg (stage r (k+6)) 2).setWidth 8 = 0))) = _
    rw [g.other 2 (by decide),e.val,iovDl]
    cases full <;> decide
  have t := cond8 o j.dest 5 0x1a _ go b202969 (by decide)
  have st : Still r k (k+8) := (((a.still.trans b.still).trans c.still).trans d.still).trans
    ((e.still.trans g.still).trans (j.still.trans t.still))
  have pres (i : BitVec 5) (hi : i ≠ 1) (hi' : i ≠ 2) (hi'' : i ≠ 13) :
      reg (stage r (k+8)) i = reg (stage r k) i := by
    rw [t.regs,j.regs,g.other i hi,e.other i hi',d.other i hi,c.regs,b.other i hi,a.other i hi'']
  have sum : reg (stage r (k+8)) 13 = reg (stage r k) 13 + reg (stage r k) 0 := by
    rw [t.regs,j.regs,g.other 13 (by decide),e.other 13 (by decide),d.other 13 (by decide),c.regs,b.other 13 (by decide),a.val]
  have fixed (i : BitVec 5) (hi : i = 4 ∨ i = 5 ∨ i = 15) :
      reg (stage r (k+8)) i = reg (stage r k) i := by
    obtain ⟨_,h1,h2,_,_,h13,_⟩ := iovHold hi
    exact pres i h1 h2 h13
  have pc := t.dest
  by_cases ok : asked.toNat ≤ (reg (stage r k) 0).toNat
  · have yes : full = true := decide_eq_true ok
    rw [yes] at pc
    rw [decide_eq_true ok,Bool.true_and]
    obtain ⟨l,done⟩ := iovBumpR o pc
    have cnt := pres 3 (by decide) (by decide) (by decide)
    rw [cnt,sum] at done
    exact ⟨l,done.pre st fixed (fun _ => ⟨pres 14 (by decide) (by decide) (by decide),cnt⟩)⟩
  · have no : full = false := decide_eq_false ok
    rw [no] at pc
    rw [decide_eq_false ok,Bool.false_and]
    have end0 := jump8 o pc 0x26 b20296b (by decide)
    have last := iovLastR o end0.dest
    have lt : cc (stage r (k+3)) 2 = true := by
      rw [cc,f,condHolds_2,Refine.cmpSpec_CF,decide_eq_true (Nat.lt_of_not_ge ok)]
    have cl : reg (stage r (k+5)) 1 = 1 := by
      rw [e.other 1 (by decide),d.val,lt,c.regs,b.val]
      rfl
    have mode : lo (stage r (k+9)) 1 = 2 := by
      rw [lo,end0.regs,t.regs,j.regs,g.val,lo,cl]
      rfl
    rw [ite_eq_left mode,end0.regs,sum] at last
    exact ⟨_,last.pre (st.trans end0.still) (fun i hi => (end0.regs i).trans (fixed i hi))
      (by intro eqFalse; contradiction)⟩

private theorem iovPostR (o : Ordinary r) (h : Reached r k root 0x202943)
    (size : Contains (r.state k).cpu.external (reg (stage r k) 14) asked) :
    let a := iovAdvance (reg (stage r k) 13) asked (reg (stage r k) 0)
    ∃ l, IovNext r k l root false (a.1 && decide (reg (stage r k) 3 ≠ 1)) a.2 := by
  let v := reg (stage r k) 0
  have a : Changed r k root 0x20294d 1 parked :=
    Dispatch.mov64Imm64Step o h 0x48 0xb9 (by decide) (by unfold MovImmOpcode; decide) parked b202943
  obtain ⟨b,f⟩ := cmp64RRStep o a.dest 0x48 0xc8 (by decide) rfl b20294d
  have z : cc (stage r (k+2)) 4 = (v == parked) := by
    rw [cc,f,condHolds_4,cmpSpec_ZF]
    change (reg (stage r (k+1)) 0 == reg (stage r (k+1)) 1) = _
    rw [a.val,a.other 0 (by decide)]
  have c := cond8 o b.dest 4 0x1e _ z b202950 (by decide)
  have st : Still r k (k+3) := (a.still.trans b.still).trans c.still
  have keep (i : BitVec 5) (hi : i ≠ 1) : reg (stage r (k+3)) i = reg (stage r k) i := by
    rw [c.regs,b.regs,a.other i hi]
  have pc := c.dest
  dsimp only
  by_cases park : v = parked
  · rw [beq_iff_eq.mpr park] at pc
    have end0 := iovBadR o pc
    rw [keep 13 (by decide),keep 0 (by decide)] at end0
    rw [iovAdvance_error (.inl park)]
    exact ⟨_,end0.pre st (fun j hj => keep j (iovHold hj).2.1) (by intro eqFalse; contradiction)⟩
  rw [beq_eq_false_iff_ne.mpr park] at pc
  obtain ⟨d,_,sg⟩ := test64SelfStep o pc 0x48 0xc0 (by decide) rfl rfl b202952
  change cc (stage r (k+4)) 8 = (reg (stage r (k+3)) 0).msb at sg
  rw [keep 0 (by decide)] at sg
  have e := cond8 o d.dest 8 0x19 _ sg b202955 (by decide)
  have st' : Still r k (k+5) := (st.trans d.still).trans e.still
  have eq (i : BitVec 5) (hi : i ≠ 1) : reg (stage r (k+5)) i = reg (stage r k) i := by
    rw [e.regs,d.regs,keep i hi]
  have pc' := e.dest
  cases neg : (reg (stage r k) 0).msb with
  | true =>
    rw [neg] at pc'
    have end0 := iovBadR o pc'
    rw [eq 13 (by decide),eq 0 (by decide)] at end0
    rw [iovAdvance_error (.inr neg)]
    exact ⟨_,end0.pre st' (fun j hj => eq j (iovHold hj).2.1) (by intro eqFalse; contradiction)⟩
  | false =>
    rw [neg] at pc'
    have size' := size.move st'.frame
    rw [←eq 14 (by decide)] at size'
    obtain ⟨l,next⟩ := iovNormalR o pc' size'
    rw [eq 13 (by decide),eq 0 (by decide),eq 3 (by decide)] at next
    have normal : ¬ (reg (stage r k) 0 = parked ∨ (reg (stage r k) 0).msb = true) :=
      fun bad => bad.elim park (fun eq => Bool.false_ne_true (neg.symm.trans eq))
    rw [iovAdvance,ite_eq_right normal]
    exact ⟨_,next.pre st' (fun j hj => eq j (iovHold hj).2.1) (fun _ => ⟨eq 14 (by decide),eq 3 (by decide)⟩)⟩

private theorem iovLastW (o : Ordinary r) (h : Reached r k root 0x202a93) :
    IovNext r k (k+3) root true false
      (if lo (stage r k) 1 = 2 then reg (stage r k) 13 else reg (stage r k) 12) := by
  obtain ⟨a,f⟩ := cmp32Imm8Step o h 0xf9 2 rfl rfl b202a93
  have b := iovCmovz o a.dest b202a96
  have c := jump8 o b.dest 3 b202a9a (by decide)
  refine ⟨(a.still.trans b.still).trans c.still,c.dest,?_,?_,by intro eqFalse; contradiction⟩
  · change reg (stage r (k+3)) 12 = _
    rw [c.regs,b.val,cc,f,condHolds_4,cmpSpec_ZF,a.regs,a.regs]
    change (if (lo (stage r k) 1 == 2) then _ else _) = _
    simp only [beq_iff_eq]
  · intro j hj
    rw [c.regs,b.other j (iovHold hj).2.2.2.2.1,a.regs]

private theorem iovBadW (o : Ordinary r) (h : Reached r k root 0x202a70) :
    IovNext r k (k+10) root true false
      (if reg (stage r k) 13 = 0 then reg (stage r k) 0 else reg (stage r k) 13) := by
  obtain ⟨a,z,_⟩ := test64SelfStep o h 0x4d 0xed (by decide) rfl rfl b202a70
  have b := iovCmovnz o a.dest b202a73
  have c : Changed r (k+2) root 0x202a7c 1 1 :=
    mov32Imm32Step o b.dest 0xb9 (by unfold MovImmOpcode; decide) 1 b202a77
  have d : Changed r (k+3) root 0x202a7e 2 0 := xor32SelfStep o c.dest 0xd2 rfl rfl b202a7c
  have e : Changed r (k+4) root 0x202a81 12 (reg (stage r (k+4)) 0) :=
    mov64RRStep o d.dest 0x49 0xc4 (by decide) rfl b202a7e
  obtain ⟨f,z'⟩ := test8SelfStep o e.dest 0xd2 rfl (by decide) (by decide) rfl b202a81
  have eq : cc (stage r (k+6)) 4 = true := by
    rw [z']; change decide ((reg (stage r (k+5)) 2).setWidth 8 = 0) = true
    rw [e.other 2 (by decide),d.val]; decide
  have g := cond8 o f.dest 4 14 true eq b202a83 (by decide)
  have last := iovLastW o g.dest
  have val : reg (stage r (k+7)) 12 =
      if reg (stage r k) 13 = 0 then reg (stage r k) 0 else reg (stage r k) 13 := by
    rw [g.regs,f.regs,e.val,d.other 0 (by decide),c.other 0 (by decide),b.val,
        cc,condHolds_5,←condHolds_4,←cc,z,a.regs,a.regs]
    change (if !(decide (reg (stage r k) 13 = 0)) then _ else _) = _
    simp
  have ne : lo (stage r (k+7)) 1 ≠ 2 := by
    rw [lo,g.regs,f.regs,e.other 1 (by decide),d.other 1 (by decide),c.val]; decide
  rw [ite_eq_right ne,val] at last
  refine last.pre (((a.still.trans b.still).trans (c.still.trans d.still)).trans
    ((e.still.trans f.still).trans g.still)) ?_ (by intro eqFalse; contradiction)
  intro j hj
  obtain ⟨j0,j1,j2,_,j12,_⟩ := iovHold hj
  rw [g.regs,f.regs,e.other j j12,d.other j j2,c.other j j1,b.other j j0,a.regs]

private theorem iovBumpW (o : Ordinary r) (h : Reached r k root 0x202a85) :
    ∃ l, IovNext r k l root true (decide (reg (stage r k) 3 ≠ 1)) (reg (stage r k) 13) := by
  have a : Changed r k root 0x202a89 14 (reg (stage r k) 14 + 16) :=
    add64Imm8Step o h 0x49 0xc6 16 (by decide) rfl rfl b202a85
  obtain ⟨b,f⟩ := iovDec o a.dest b202a89
  have nz : cc (stage r (k+2)) 5 = decide (reg (stage r k) 3 ≠ 1) := by
    rw [cc,condHolds_5,←condHolds_4,f,decSpec_zf,a.other 3 (by decide)]
    simp
    constructor
    · intro e
      exact (BitVec.sub_add_cancel (reg (stage r k) 3#5) 1#64).symm.trans (congrArg (fun x : Word => x + 1#64) e)
    · intro e; rw [e]; rfl
  have c := cond8 o b.dest 5 0xa2 _ nz b202a8c (by decide)
  have st : Still r k (k+3) := (a.still.trans b.still).trans c.still
  have pres (j : BitVec 5) (hj : j = 4 ∨ j = 5 ∨ j = 15) :
      reg (stage r (k+3)) j = reg (stage r k) j := by
    obtain ⟨_,_,_,j3,_,_,j14⟩ := iovHold hj
    rw [c.regs,b.other j j3,a.other j j14]
  have pc := c.dest
  by_cases eq : reg (stage r k) 3 = 1
  · rw [decide_eq_false (fun ne => ne eq)] at pc ⊢
    have d : Changed r (k+3) root 0x202a93 1 2 :=
      mov32Imm32Step o pc 0xb9 (by unfold MovImmOpcode; decide) 2 b202a8e
    have last := iovLastW o d.dest
    have mode : lo (stage r (k+4)) 1 = 2 := by rw [lo,d.val]; rfl
    have sum : reg (stage r (k+4)) 13 = reg (stage r k) 13 := by
      rw [d.other 13 (by decide),c.regs,b.other 13 (by decide),a.other 13 (by decide)]
    rw [ite_eq_left mode,sum] at last
    exact ⟨_,last.pre (st.trans d.still) (fun j hj => (d.other j (iovHold hj).2.1).trans (pres j hj)) (by intro eqFalse; contradiction)⟩
  · rw [decide_eq_true eq] at pc ⊢
    refine ⟨_,st,pc,?_,pres,?_⟩
    · change reg (stage r (k+3)) 13 = _
      rw [c.regs,b.other 13 (by decide),a.other 13 (by decide)]
    · intro
      rw [c.regs,b.other 14 (by decide),a.val,c.regs,b.val,a.other 3 (by decide)]
      exact ⟨rfl,rfl⟩

private theorem iovNormalW (o : Ordinary r) (h : Reached r k root 0x202a57)
    (size : Contains (r.state k).cpu.external (reg (stage r k) 14) asked) :
    ∃ l, IovNext r k l root true
      (decide (asked.toNat ≤ (reg (stage r k) 0).toNat) && decide (reg (stage r k) 3 ≠ 1))
      (reg (stage r k) 13 + reg (stage r k) 0) := by
  have a := iovAdd o h b202a57
  have b : Changed r (k+1) root 0x202a5c 1 0 := xor32SelfStep o a.dest 0xc9 rfl rfl b202a5a
  have addr : (AddrMode.base 14 .none).addr (stage r (k+2)) 0x202a5f = reg (stage r k) 14 := by
    change reg (stage r (k+2)) 14 + 0#64 = _
    rw [BitVec.add_zero,b.other 14 (by decide),a.other 14 (by decide)]
  have saved := size.move (a.still.trans b.still).frame
  obtain ⟨c,f⟩ := StackCopy.compareRax o b.dest (.base 14 .none) (by decide) rfl rfl b202a5c addr saved.writable.toBacked
  rw [saved.value,b.other 0 (by decide),a.other 0 (by decide)] at f
  obtain ⟨d,fd⟩ := iovSetb o c.dest b202a5f
  let full := decide (asked.toNat ≤ (reg (stage r k) 0).toNat)
  have ge : cc (stage r (k+4)) 3 = full := by
    rw [cc,fd,f,condHolds_3,Refine.cmpSpec_CF]
    unfold full
    by_cases lt : (reg (stage r k) 0).toNat < asked.toNat
    · rw [decide_eq_true lt,decide_eq_false (Nat.not_le.mpr lt)]; rfl
    · rw [decide_eq_false lt,decide_eq_true (Nat.le_of_not_gt lt)]; rfl
  have e : Changed r (k+4) root 0x202a65 2 (mergeGPR 8 (if full then 1#8 else 0#8) (reg (stage r (k+4)) 2)) :=
    setccStep o d.dest 3 0xc2 rfl (by decide) _ ge b202a62
  have g := iovDouble o e.dest b202a65
  obtain ⟨j,z⟩ := test8SelfStep o g.dest 0xd2 rfl (by decide) (by decide) rfl b202a67
  have go : cc (stage r (k+7)) 5 = full := by
    rw [cc,condHolds_5,←condHolds_4,←cc,z]
    change (!(decide ((reg (stage r (k+6)) 2).setWidth 8 = 0))) = _
    rw [g.other 2 (by decide),e.val,iovDl]
    cases full <;> decide
  have t := cond8 o j.dest 5 0x1a _ go b202a69 (by decide)
  have st : Still r k (k+8) := (((a.still.trans b.still).trans c.still).trans d.still).trans
    ((e.still.trans g.still).trans (j.still.trans t.still))
  have pres (i : BitVec 5) (hi : i ≠ 1) (hi' : i ≠ 2) (hi'' : i ≠ 13) :
      reg (stage r (k+8)) i = reg (stage r k) i := by
    rw [t.regs,j.regs,g.other i hi,e.other i hi',d.other i hi,c.regs,b.other i hi,a.other i hi'']
  have sum : reg (stage r (k+8)) 13 = reg (stage r k) 13 + reg (stage r k) 0 := by
    rw [t.regs,j.regs,g.other 13 (by decide),e.other 13 (by decide),d.other 13 (by decide),c.regs,b.other 13 (by decide),a.val]
  have fixed (i : BitVec 5) (hi : i = 4 ∨ i = 5 ∨ i = 15) :
      reg (stage r (k+8)) i = reg (stage r k) i := by
    obtain ⟨_,h1,h2,_,_,h13,_⟩ := iovHold hi
    exact pres i h1 h2 h13
  have pc := t.dest
  by_cases ok : asked.toNat ≤ (reg (stage r k) 0).toNat
  · have yes : full = true := decide_eq_true ok
    rw [yes] at pc
    rw [decide_eq_true ok,Bool.true_and]
    obtain ⟨l,done⟩ := iovBumpW o pc
    have cnt := pres 3 (by decide) (by decide) (by decide)
    rw [cnt,sum] at done
    exact ⟨l,done.pre st fixed (fun _ => ⟨pres 14 (by decide) (by decide) (by decide),cnt⟩)⟩
  · have no : full = false := decide_eq_false ok
    rw [no] at pc
    rw [decide_eq_false ok,Bool.false_and]
    have end0 := jump8 o pc 0x26 b202a6b (by decide)
    have last := iovLastW o end0.dest
    have lt : cc (stage r (k+3)) 2 = true := by
      rw [cc,f,condHolds_2,Refine.cmpSpec_CF,decide_eq_true (Nat.lt_of_not_ge ok)]
    have cl : reg (stage r (k+5)) 1 = 1 := by
      rw [e.other 1 (by decide),d.val,lt,c.regs,b.val]
      rfl
    have mode : lo (stage r (k+9)) 1 = 2 := by
      rw [lo,end0.regs,t.regs,j.regs,g.val,lo,cl]
      rfl
    rw [ite_eq_left mode,end0.regs,sum] at last
    exact ⟨_,last.pre (st.trans end0.still) (fun i hi => (end0.regs i).trans (fixed i hi))
      (by intro eqFalse; contradiction)⟩

private theorem iovPostW (o : Ordinary r) (h : Reached r k root 0x202a43)
    (size : Contains (r.state k).cpu.external (reg (stage r k) 14) asked) :
    let a := iovAdvance (reg (stage r k) 13) asked (reg (stage r k) 0)
    ∃ l, IovNext r k l root true (a.1 && decide (reg (stage r k) 3 ≠ 1)) a.2 := by
  let v := reg (stage r k) 0
  have a : Changed r k root 0x202a4d 1 parked :=
    Dispatch.mov64Imm64Step o h 0x48 0xb9 (by decide) (by unfold MovImmOpcode; decide) parked b202a43
  obtain ⟨b,f⟩ := cmp64RRStep o a.dest 0x48 0xc8 (by decide) rfl b202a4d
  have z : cc (stage r (k+2)) 4 = (v == parked) := by
    rw [cc,f,condHolds_4,cmpSpec_ZF]
    change (reg (stage r (k+1)) 0 == reg (stage r (k+1)) 1) = _
    rw [a.val,a.other 0 (by decide)]
  have c := cond8 o b.dest 4 0x1e _ z b202a50 (by decide)
  have st : Still r k (k+3) := (a.still.trans b.still).trans c.still
  have keep (i : BitVec 5) (hi : i ≠ 1) : reg (stage r (k+3)) i = reg (stage r k) i := by
    rw [c.regs,b.regs,a.other i hi]
  have pc := c.dest
  dsimp only
  by_cases park : v = parked
  · rw [beq_iff_eq.mpr park] at pc
    have end0 := iovBadW o pc
    rw [keep 13 (by decide),keep 0 (by decide)] at end0
    rw [iovAdvance_error (.inl park)]
    exact ⟨_,end0.pre st (fun j hj => keep j (iovHold hj).2.1) (by intro eqFalse; contradiction)⟩
  rw [beq_eq_false_iff_ne.mpr park] at pc
  obtain ⟨d,_,sg⟩ := test64SelfStep o pc 0x48 0xc0 (by decide) rfl rfl b202a52
  change cc (stage r (k+4)) 8 = (reg (stage r (k+3)) 0).msb at sg
  rw [keep 0 (by decide)] at sg
  have e := cond8 o d.dest 8 0x19 _ sg b202a55 (by decide)
  have st' : Still r k (k+5) := (st.trans d.still).trans e.still
  have eq (i : BitVec 5) (hi : i ≠ 1) : reg (stage r (k+5)) i = reg (stage r k) i := by
    rw [e.regs,d.regs,keep i hi]
  have pc' := e.dest
  cases neg : (reg (stage r k) 0).msb with
  | true =>
    rw [neg] at pc'
    have end0 := iovBadW o pc'
    rw [eq 13 (by decide),eq 0 (by decide)] at end0
    rw [iovAdvance_error (.inr neg)]
    exact ⟨_,end0.pre st' (fun j hj => eq j (iovHold hj).2.1) (by intro eqFalse; contradiction)⟩
  | false =>
    rw [neg] at pc'
    have size' := size.move st'.frame
    rw [←eq 14 (by decide)] at size'
    obtain ⟨l,next⟩ := iovNormalW o pc' size'
    rw [eq 13 (by decide),eq 0 (by decide),eq 3 (by decide)] at next
    have normal : ¬ (reg (stage r k) 0 = parked ∨ (reg (stage r k) 0).msb = true) :=
      fun bad => bad.elim park (fun eq => Bool.false_ne_true (neg.symm.trans eq))
    rw [iovAdvance,ite_eq_right normal]
    exact ⟨_,next.pre st' (fun j hj => eq j (iovHold hj).2.1) (fun _ => ⟨eq 14 (by decide),eq 3 (by decide)⟩)⟩

theorem sysRwv_post (o : Ordinary r) (h : Reached r k root (iovRA wr))
    (size : Contains (r.state k).cpu.external (reg (stage r k) 14) asked) :
    let a := iovAdvance (reg (stage r k) 13) asked (reg (stage r k) 0)
    ∃ l, IovNext r k l root wr (a.1 && decide (reg (stage r k) 3 ≠ 1)) a.2 := by
  cases wr
  · exact iovPostR o h size
  · exact iovPostW o h size

def IovWrites (sp : Word) (d : Harness.Pipe) (x : Word) : Prop :=
  StackPart sp x ∨ Pipes.Region d x ∨ 2^32 ≤ x.toNat

private theorem iovAbove {x : Word} (ge : sp.toNat ≤ x.toNat) (hi : x.toNat < 0x1600000)
    (lo : 0x1200000 ≤ sp.toNat) : ¬ IovWrites sp d x := by
  rintro (st | rg | remote)
  · have := st.2; omega
  · have := (Dispatch.region_disjoint_low rg).2; omega
  · omega

private theorem iovMapped (fl : Flow r k l (IovWrites sp d)) (wire : Mapped (r.state k).cpu.external d wr) :
    Mapped (r.state l).cpu.external d wr := by
  have keep {x : Word} (hi : x.toNat+4 ≤ 0x212960) :
      ramReadU32 (r.state l).cpu.external x = ramReadU32 (r.state k).cpu.external x := by
    apply Pipes.word_congr
    intro i lt
    have eq := small_add (a := x) (i := i) (by omega)
    refine congrArg (fun o : Option UInt8 => o.getD 0) (fl.frame _ (.inl (by omega)) ?_)
    rintro (st | rg | remote)
    · have := st.1; omega
    · have := (Dispatch.region_disjoint_low rg).1; omega
    · omega
  have rd {x : Word} {j : Nat} (b : Backed (r.state k).cpu.external x j) (hi : x.toNat+j ≤ 0x1600000) :
      Backed (r.state l).cpu.external x j := by
    refine ⟨b.lo,b.hi,fun i lt => fl.live _ (.inl ?_) (b.live i lt)⟩
    rw [b.addr lt]; omega
  refine ⟨⟨?_,?_,?_⟩,rd wire.slot (by cases d <;> cases wr <;> decide),
    rd wire.kindBytes (by cases d <;> cases wr <;> decide),rd wire.linkBytes (by cases d <;> cases wr <;> decide),
    rd wire.peer (by cases d <;> cases wr <;> decide)⟩
  · rw [keep (by cases d <;> cases wr <;> decide)]; exact wire.number
  · rw [keep (by cases d <;> cases wr <;> decide)]; exact wire.kind
  · rw [keep (by cases d <;> cases wr <;> decide)]; exact wire.channel

def iovWord (r : KernelRun) (k : Nat) (who : Fin 16) (buf : Word) (off : Nat) : Word :=
  memLoad (r.state k).cpu.external (Transfer.userAt (Transfer.homeOf who) buf + num off) 64

def iovItems (r : KernelRun) (k : Nat) (who : Fin 16) (buf : Word) (i : Nat) : Nat → List (Word × Word)
  | 0 => []
  | m+1 => (iovWord r k who buf (16*i),iovWord r k who buf (16*i+8)) :: iovItems r k who buf (i+1) m

def SysIoCallback (r : KernelRun) (k : Nat) (root : Word) (d : Harness.Pipe) (wr : Bool)
    (buf : Word) (n : Nat) : Prop :=
  ∀ i < n, ∀ m,
    Syscall r (k+m) root (iovRA wr) d wr (iovWord r k (Pipes.actor d wr) buf (16*i))
      (iovWord r k (Pipes.actor d wr) buf (16*i+8)) →
    Pipes.Window r k m d →
    ∃ t u v e, SysIoStep r k m t u root d wr (iovWord r k (Pipes.actor d wr) buf (16*i))
      (iovWord r k (Pipes.actor d wr) buf (16*i+8)) v e ∧
      Flow r (k+m) (k+u) (IovWrites (reg (stage r (k+m)) 4) d)

theorem iovWithGap {i : Nat} {items : List (Word × Word)} {total : Word} {log : IoJournal}
    (pre : Pipes.Waits r k i n) (run : IovRun r k root d wr n items total u ans log) :
    IovRun r k root d wr i items total u ans log := by
  cases run with
  | done gap => exact .done (pre.trans gap)
  | stop front step now tail => exact .stop (pre.trans front) step now tail
  | more front step yes tail => exact .more (pre.trans front) step yes tail

private theorem iovCell {i : Nat} (arr : StackCopy.InputArray r k l sp buf who n) (le : i+8 ≤ n) :
    Contains (r.state l).cpu.external (sp + num i) (iovWord r k who buf i) :=
  ⟨(arr.area.part i 8 le rfl).cell,arr.word i 64 le⟩

private theorem iovRetR {v : Word} (o : Ordinary r) (h : Reached r k root 0x20299f)
    (s : reg (stage r k) 4 = iovSp r entry)
    (saved : Words (r.state k).cpu.external (reg (stage r entry) 4 - 48) (readStack r entry ret).tail)
    (low : ret.toNat < 2^32) (ax : reg (stage r k) 12 = v)
    : Unwound r entry k (k+9) root ret v := by
  have b : Changed r k root 0x2029a2 0 (reg (stage r k) 12) :=
    mov64RRStep o h 0x4c 0xe0 (by decide) rfl b20299f
  have a : Changed r (k+1) root 0x2029a9 4 (reg (stage r (k+1)) 4 + 264) :=
    ioAdd32 o b.dest 264 b2029a2
  have pos : reg (stage r (k+2)) 4 = reg (stage r entry) 4 - 48 := by
    rw [a.val,b.other 4 (by decide),s,iovSp,BitVec.sub_add_cancel]
  have tail := b.still.trans a.still
  have done := ioRestore o a.dest pos (saved.above (.plain tail.frame)) low b2029a9 b2029aa b2029ac
    b2029ae b2029b0 b2029b2 b2029b3
  rw [a.other 0 (by decide),b.val,ax] at done
  exact ⟨tail.trans done.steps,done.dest,done.ptr,done.answer,done.saved⟩

private theorem iovRetW {v : Word} (o : Ordinary r) (h : Reached r k root 0x202a9f)
    (s : reg (stage r k) 4 = iovSp r entry)
    (saved : Words (r.state k).cpu.external (reg (stage r entry) 4 - 48) (readStack r entry ret).tail)
    (low : ret.toNat < 2^32) (ax : reg (stage r k) 12 = v)
    : Unwound r entry k (k+9) root ret v := by
  have b : Changed r k root 0x202aa2 0 (reg (stage r k) 12) :=
    mov64RRStep o h 0x4c 0xe0 (by decide) rfl b202a9f
  have a : Changed r (k+1) root 0x202aa9 4 (reg (stage r (k+1)) 4 + 264) :=
    ioAdd32 o b.dest 264 b202aa2
  have pos : reg (stage r (k+2)) 4 = reg (stage r entry) 4 - 48 := by
    rw [a.val,b.other 4 (by decide),s,iovSp,BitVec.sub_add_cancel]
  have tail := b.still.trans a.still
  have done := ioRestore o a.dest pos (saved.above (.plain tail.frame)) low b202aa9 b202aaa b202aac
    b202aae b202ab0 b202ab2 b202ab3
  rw [a.other 0 (by decide),b.val,ax] at done
  exact ⟨tail.trans done.steps,done.dest,done.ptr,done.answer,done.saved⟩

private theorem iovRet {v : Word} (o : Ordinary r) (h : Reached r k root (iovExit wr))
    (s : reg (stage r k) 4 = iovSp r entry)
    (saved : Words (r.state k).cpu.external (reg (stage r entry) 4 - 48) (readStack r entry ret).tail)
    (low : ret.toNat < 2^32) (ax : reg (stage r k) 12 = v) :
    Unwound r entry k (k+9) root ret v := by
  cases wr
  · exact iovRetR o h s saved low ax
  · exact iovRetW o h s saved low ax

theorem iovLoop {m i j : Nat} {total : Word}
    (o : Ordinary r) (a : Entering r k root (iovEntry wr) ret 7)
    (si : reg (stage r k) 6 = num (Pipes.fd d wr).val)
    (room : Space (r.state k).cpu.external (iovSp r k) (12+pushes wr+1))
    (wire : Mapped (r.state k).cpu.external d wr)
    (handler : SysIoCallback r k root d wr buf n)
    (left : i + m + 1 = n)
    (cur : IovCursor r k (k+j) root ret buf (Pipes.actor d wr) wr n i total)
    (win : Pipes.Window r k j d)
    (pre : Flow r k (k+j) (IovWrites (reg (stage r k) 4) d)) :
    ∃ u v log, SyscallResult r k (k+u) root ret (reg (stage r k) 4) v (IovWrites (reg (stage r k) 4) d) ∧
      IovRun r k root d wr j (iovItems r k (Pipes.actor d wr) buf i (m+1)) total u v log := by
  induction m generalizing i j total with
  | _ =>
    let who := Pipes.actor d wr
    let base := iovWord r k who buf (16*i)
    let size := iovWord r k who buf (16*i+8)
    have bound := cur.left
    have entries := cur.cap
    have baseAt : reg (stage r (k+j)) 14 + 0xfffffffffffffff8 = iovSp r k + num (16*i) := by
      rw [cur.field,←num_add,BitVec.add_assoc (iovSp r k),BitVec.add_assoc (num (16*i))]
      change iovSp r k + (num (16*i) + 0#64) = _
      rw [BitVec.add_zero]
    have fdAt : reg (stage r (k+j)) 5 + 0xffffffffffffffd0 = reg (stage r k) 4 - 48 - 8 := by
      rw [cur.bp]
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (reg (stage r k) 4 + ·) (by decide)
    have cSize := iovCell (i := 16*i+8) cur.input (by omega)
    obtain ⟨call,window,gap,callFl,ptr,keep⟩ := sysRwv_invoke (wr := wr) (buf := base) (asked := size)
      o cur.dest cur.proc (iovMapped pre wire) win (by rw [baseAt]; exact iovCell cur.input (by omega))
      (by rw [cur.field]; exact cSize) (by rw [fdAt,←si]; exact cur.fd)
      (by rw [cur.ptr]; exact flowSpace pre room)
    obtain ⟨t,u,v,e,step,fl⟩ := handler i bound (j+5) call window
    have back := step.receipt.returned
    have nextWin := step.receipt.next
    have same (x : BitVec 5) (hx : callee x) (ne : x ≠ 4) :
        reg (stage r (k+u)) x = reg (stage r (k+j)) x :=
      (back.saved x hx ne).trans (keep x hx ne)
    have rsp : reg (stage r (k+u)) 4 = iovSp r k := by
      rw [back.ptr,ptr,cur.ptr,BitVec.sub_add_cancel]
    rw [ptr,cur.ptr] at fl
    rw [cur.ptr] at callFl
    have below := sub8Bound room.fst
    have span : Flow r (k+j) (k+u) (IovWrites (iovSp r k) d) :=
      (callFl.allow (fun _ st => Or.inl st)).trans (fl.allow fun x hit =>
        hit.imp_left (fun st => ⟨st.1,by have := st.2; omega⟩))
    have low := cur.input.area.lo
    have above : Pipes.Above (r.state (k+u)).cpu.external (r.state (k+j)).cpu.external (iovSp r k) :=
      fun x ge hi => span.frame _ (.inl hi) (iovAbove ge hi low)
    have sizeBack : Contains (r.state (k+u)).cpu.external (reg (stage r (k+u)) 14) size := by
      rw [same 14 (by decide) (by decide),cur.field]
      apply cSize.above _ above
      have hi := cur.input.area.hi
      rw [num,small_add (a := iovSp r k) (i := 16*i+8) (by omega)]; omega
    obtain ⟨l,post⟩ := sysRwv_post o back.dest sizeBack
    have le : k ≤ l := Nat.le_trans (Nat.le_add_right _ u) post.still.order
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [same 13 (by decide) (by decide),cur.sum,back.answer,same 3 (by decide) (by decide),cur.count] at post
    have cnt : num (n-i) ≠ 1 ↔ i+1 < n := by
      have eq : (num (n-i)).toNat = n-i := by
        rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      constructor
      · intro ne
        have : n-i ≠ 1 := fun h => ne (by rw [h]; rfl)
        omega
      · intro lt e
        rw [e] at eq
        change 1 = n-i at eq
        omega
    let val := iovAdvance total size v
    have test : decide (num (n-i) ≠ 1) = decide (i+1 < n) := by simp only [cnt]
    rw [test] at post
    have all := span.trans (.plain post.still)
    obtain ⟨l0,l1,l2⟩ := iovLe a
    have finished := pre.trans (all.allow (Q := IovWrites (reg (stage r k) 4) d) fun x hit =>
      hit.imp_left (fun st => ⟨st.1,by have := st.2; omega⟩))
    have atEnd : Pipes.Above (r.state (k+q)).cpu.external (r.state (k+j)).cpu.external (iovSp r k) :=
      fun x ge hi => all.frame _ (.inl hi) (iovAbove ge hi low)
    have saved := cur.image.above (mem' := (r.state (k+q)).cpu.external)
      (fun x ge hi => atEnd x (by omega) hi)
    have rsp' := (post.preserved 4 (.inl rfl)).trans rsp
    have exit (done : (val.1 && decide (i+1 < n)) = false) :
        SyscallResult r k (k+(q+9)) root ret (reg (stage r k) 4) val.2 (IovWrites (reg (stage r k) 4) d) ∧
        Pipes.Waits r k u (q+9) := by
      change IovNext r (k+u) (k+q) root wr (val.1 && decide (i+1 < n)) val.2 at post
      rw [done] at post
      have unwind := iovRet (wr := wr) o post.dest rsp' saved a.low (v := val.2) post.result
      exact ⟨ioRebase unwind finished,Pipes.Waits.plain nextWin.frames (post.still.trans unwind.steps)⟩
    by_cases short : val.1 = false
    · obtain ⟨result,tail⟩ := exit (by rw [short,Bool.false_and])
      refine ⟨_,_,[(t,e)],result,?_⟩
      rw [iovItems]
      exact .stop gap step short tail
    have full : val.1 = true := by cases h : val.1 with | true => rfl | false => exact False.elim (short h)
    by_cases last : i+1 < n
    · have advance : (val.1 && decide (i+1 < n)) = true := by rw [full,decide_eq_true last]; rfl
      change IovNext r (k+u) (k+q) root wr (val.1 && decide (i+1 < n)) val.2 at post
      rw [advance] at post
      obtain ⟨inc,dec⟩ := post.more rfl
      have input := cur.input.keep all (fun z lt => by
        have hi := cur.input.area.hi
        apply iovAbove _ _ low <;> rw [cur.input.area.addr lt] <;> omega)
      have nxt : IovCursor r k (k+q) root ret buf who wr n (i+1) val.2 := by
        refine ⟨post.dest,?_,?_,rsp',?_,?_,post.result,cur.fd.above l0 atEnd,saved,input,last,entries⟩
        · rw [post.preserved 15 (.inr (.inr rfl)),same 15 (by decide) (by decide),cur.proc]
        · rw [post.preserved 5 (.inr (.inl rfl)),same 5 (by decide) (by decide),cur.bp]
        · rw [inc,same 14 (by decide) (by decide),cur.field,BitVec.add_assoc]
          change iovSp r k + (num (16*i+8) + num 16) = _
          rw [num_add,show 16*i+8+16 = 16*(i+1)+8 by omega]
        · rw [dec,same 3 (by decide) (by decide),cur.count,
            show n-i = n-(i+1)+1 by omega,←num_inc,BitVec.add_sub_cancel]
      first
      | omega
      | rename_i rem ih
        obtain ⟨endAt,answer,log,result,tail⟩ := ih (i := i+1) (by omega) nxt (nextWin.over (.plain post.still)) finished
        refine ⟨_,_,(t,e)::log,result,?_⟩
        rw [iovItems]
        exact .more gap step full (iovWithGap (.plain nextWin.frames post.still) tail)
    · obtain ⟨result,tail⟩ := exit (by rw [decide_eq_false last,Bool.and_false])
      refine ⟨_,_,[(t,e)],result,?_⟩
      rw [iovItems]
      first
      | exact .more gap step full (.done tail)
      | omega

section ScalarFrames
open Pipes (Over Static Above Area Region Window Frames Waits base baseLow sampleAt HoldsBytes actor process openAt)
variable {addr response : Word}

private theorem iovReadInspect (s : Syscall r k root ret d false addr asked) (o : Ordinary r) :
    Still r (k+25) (k+34) := by
  have sel : Selected r k (k+25) root ret d false addr asked := s.select o
  have file : reg (stage r (k+25)) 12 = openAt d false := sel.file
  have a1 := loadField o sel.dest 0 (.sib 12 none 0 (.d8 4)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+25)) 12 + 4 = _; rw [file]) sel.wire.kindBytes
  have v1 : reg (stage r (k+26)) 0 = 3 := a1.val.trans (by rw [sel.wire.kind]; rfl)
  obtain ⟨b1, tb1⟩ := cmpKind o a1.dest 0xf8 1 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (k+27)) = cmpSpec (lo (stage r (k+26)) 0) 1 at tb1
  have c1 := cond32 o b1.dest 4 0xdb false (by rw [cc, tb1, lo, v1]; rfl)
    (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨e1, te1⟩ := cmpKind o c1.dest 0xf8 2 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (k+29)) = cmpSpec (lo (stage r (k+28)) 0) 2 at te1
  have f1 := cond32 o e1.dest 4 0xc9 false (by rw [cc, te1, lo, c1.regs, b1.regs, v1]; rfl)
    (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨g1, tg1⟩ := cmpKind o f1.dest 0xf8 3 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (k+31)) = cmpSpec (lo (stage r (k+30)) 0) 3 at tg1
  have z1 := cond32 o g1.dest 5 0xd6 false
    (by rw [cc, tg1, lo, f1.regs, e1.regs, c1.regs, b1.regs, v1]; rfl)
    (by constructor; decide; decide; kernel_rfl) (by decide)
  have st1 : Still r (k+25) (k+32) :=
    ((a1.still.trans b1.still).trans (c1.still.trans e1.still)).trans (f1.still.trans (g1.still.trans z1.still))
  have rt : Body r k (k+32) root 0x2025a9 ret d false addr asked 12 (openAt d false) := s.readType o
  obtain ⟨a2, f2⟩ := isEmpty1 o rt.dest (by constructor; decide; decide; kernel_rfl)
  rw [rt.count] at f2
  have b2 := cond32 o a2.dest 4 0x14e _ f2 (by constructor; decide; decide; kernel_rfl) (by decide)
  have st2 : Still r (k+32) (k+34) := a2.still.trans b2.still
  exact st1.trans st2

private theorem iovWriteInspect (s : Syscall r k root ret d true addr asked) (o : Ordinary r) :
    Still r (k+21) (k+31) := by
  have sel : Selected r k (k+21) root ret d true addr asked := s.select o
  have file : reg (stage r (k+21)) 14 = openAt d true := sel.file
  have a1 := loadField o sel.dest 6 (.base 14 (.d8 4)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+21)) 14 + 4 = _; rw [file]) sel.wire.kindBytes
  have v1 : reg (stage r (k+22)) 6 = 4 := a1.val.trans (by rw [sel.wire.kind]; rfl)
  have b1 := writeDefault o a1.dest
  obtain ⟨c1, tc1⟩ := cmpKind o b1.dest 0xfe 1 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (k+24)) = cmpSpec (lo (stage r (k+23)) 6) 1 at tc1
  have e1 := cond8 o c1.dest 4 0x4f false (by rw [cc, tc1, lo, b1.other 6 (by decide), v1]; rfl)
    (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨f1, tf1⟩ := cmpKind o e1.dest 0xfe 4 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (k+26)) = cmpSpec (lo (stage r (k+25)) 6) 4 at tf1
  have z1 := cond32 o f1.dest 5 0x11e false
    (by rw [cc, tf1, lo, e1.regs, c1.regs, b1.other 6 (by decide), v1]; rfl)
    (by constructor; decide; decide; kernel_rfl) (by decide)
  have st1 : Still r (k+21) (k+27) :=
    (a1.still.trans (b1.still.trans c1.still)).trans (e1.still.trans (f1.still.trans z1.still))
  have wt : Body r k (k+27) root 0x20279b ret d true addr asked 14 (openAt d true) := sel.writeType o
  have a2 := loadField o wt.dest 0 (.base 14 (.d8 8)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+27)) 14 + 8 = _; rw [wt.ref]) wt.wire.linkBytes
  have b2 := writeStride o a2.dest (by constructor; decide; decide; kernel_rfl)
  have off2 : reg (stage r (k+29)) 14 = stride d := by
    have hval : reg (stage r (k+28)) 0 = num (Pipes.index d).val := by
      have := a2.val; rw [wt.wire.channel] at this; exact this
    rw [b2.val, hval]; cases d <;> rfl
  have pr2 := a2.still.trans b2.still
  obtain ⟨c2, fl2⟩ := peerGone o b2.dest (.base 14 (.d32 0x212964)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+29)) 14 + 0x212964 = base d + 4; rw [off2]; cases d <;> rfl)
    (wt.wire.plain pr2.frame).peer
  have e2 := cond32 o c2.dest 4 0x95 _ fl2 (by constructor; decide; decide; kernel_rfl) (by decide)
  have st2 : Still r (k+27) (k+31) := pr2.trans (c2.still.trans e2.still)
  exact st1.trans st2

private theorem iovWriteCount (s : Syscall r k root ret d true addr asked) (o : Ordinary r)
    (peer : (sampleAt r k d).buffer.reader = true) : Still r (k+21) (k+33) := by
  have wr0 : Body r k (k+31) root 0x2027b4 ret d true addr asked 14 (stride d) := by
    have := s.inspectWrite o; rwa [ite_eq_left peer] at this
  obtain ⟨a3, f3⟩ := isEmpty1 o wr0.dest (by constructor; decide; decide; kernel_rfl)
  rw [wr0.count] at f3
  have b3 := cond32 o a3.dest 4 0x95 _ f3 (by constructor; decide; decide; kernel_rfl) (by decide)
  have st3 : Still r (k+31) (k+33) := a3.still.trans b3.still
  exact (iovWriteInspect s o).trans st3

private theorem iovWriteCheck (s : Syscall r k root ret d true addr asked) (o : Ordinary r)
    (peer : (sampleAt r k d).buffer.reader = true) (pos : asked ≠ 0)
    (area : Area (r.state k).cpu.external d) (bound : used r k d ≤ 4096)
    (fit : ¬ used r k d + amount asked ≤ 4096) : Still r (k+21) (k+37) := by
  have wr0 := s.inspectWrite o
  rw [ite_eq_left peer] at wr0
  have wc : Body r k (k+33) root 0x2027bd ret d true addr asked 14 (stride d) := by
    have := wr0.writeCount o; rwa [ite_eq_right pos] at this
  have a4 := ringMax o wc.dest
  have step4 := wc.over.trans (.plain a4.still)
  have us4 : used r (k+34) d = used r k d := step4.frame.used d
  have b4 := subUsed o a4.dest (step4.frame.area area) (by rw [us4]; omega)
    ((a4.other 14 (by decide)).trans wc.ref) a4.val
  obtain ⟨c4, cmp4⟩ := Loop.compare o b4.dest 0xc3 rfl (by constructor; decide; decide; kernel_rfl)
  have cond4 : cc (stage r (k+36)) 6 = false := by
    have cap := amount_bound asked
    change flags (stage r (k+36)) = cmpSpec (reg (stage r (k+35)) 3) (reg (stage r (k+35)) 0) at cmp4
    rw [cc, cmp4, belowOrEqual, b4.val, us4, b4.other 3 (by decide), a4.other 3 (by decide), wc.cap,
      num_small (i := amount asked) (by omega), num_small (i := 4096 - used r k d) (by omega)]
    exact decide_eq_false (by omega)
  have e4 := cond32 o c4.dest 6 0x84 false cond4 (by constructor; decide; decide; kernel_rfl) (by decide)
  have st4 : Still r (k+33) (k+37) := (a4.still.trans b4.still).trans (c4.still.trans e4.still)
  exact (iovWriteCount s o peer).trans st4

private theorem iovreadZero (s : Path r k l root 0x202700 ret d false) (o : Ordinary r) :
    Still r l (l+10) := by
  have a := clearResult o s.dest (by constructor; decide; decide; kernel_rfl)
  have b : Retained r (l+1) root 0x202686 := jump8 o a.dest 0x82 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨p,_⟩ := s.answerOnly a b
  exact (a.still.trans b.still).trans (p.stack.read o p.dest).steps

private theorem iovwriteZero (s : Path r k l root 0x202852 ret d true) (o : Ordinary r) :
    Still r l (l+6) := by
  have a := clearResult o s.dest (by constructor; decide; decide; kernel_rfl)
  have b : Retained r (l+1) root 0x2028b9 := jump8 o a.dest 0x63 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨p,_⟩ := s.answerOnly a b
  exact (a.still.trans b.still).trans (p.stack.write o p.dest).steps

private theorem iovnoReader (s : Path r k l root 0x202849 ret d true) (o : Ordinary r) :
    Still r l (l+6) := by
  have a := peerLost o s.dest
  have b : Retained r (l+1) root 0x2028b9 := jump8 o a.dest 0x67 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨p,_⟩ := s.answerOnly a b
  exact (a.still.trans b.still).trans (p.stack.write o p.dest).steps

private theorem iovnoRoom (s : Path r k l root 0x2027d2 ret d true) (o : Ordinary r) :
    Still r l (l+6) := by
  have a := parkWord o s.dest
  have b : Retained r (l+1) root 0x2028b9 := jump32 o a.dest 0xd8 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨p,_⟩ := s.answerOnly a b
  exact (a.still.trans b.still).trans (p.stack.write o p.dest).steps

theorem sysIoStep_stopFlow {ticks : Nat} (h : Syscall r k root ret d wr addr asked) (o : Ordinary r)
    (space : Area (r.state k).cpu.external d) (bound : used r k d ≤ 4096)
    (stop : decision r k d wr asked = .stop ticks response) :
    Flow r k (k+ticks) (StackPart (reg (stage r k) 4)) := by
  unfold decision choose at stop
  dsimp only at stop
  cases wr with
  | false =>
    by_cases zero : asked = 0
    · subst asked
      simp only [Bool.false_eq_true,ite_false,ite_true] at stop
      cases stop
      have b := (h.readType o).readCount o
      rw [ite_eq_left rfl] at b
      exact ((Dispatch.readStartFlow (depth := 12) o h.toEntering).trans (.plain (Dispatch.selectStill h o))).trans
        (.plain ((iovReadInspect h o).trans (iovreadZero b.toPath o)))
    by_cases empty : used r k d = 0
    · unfold used at empty
      simp only [Bool.false_eq_true,ite_false,zero,empty,ite_true] at stop
      cases stop
      exact Dispatch.emptyReadFlow h o zero space empty
    unfold used at empty
    simp only [Bool.false_eq_true,ite_false,zero,empty] at stop
    cases stop
  | true =>
    have start : Flow r k (k+21) (StackPart (reg (stage r k) 4)) :=
      (Dispatch.writeStartFlow (depth := 12) o h.toEntering).trans (.plain (Dispatch.selectStill h o))
    cases rd : (sampleAt r k d).buffer.reader with
    | false =>
      simp only [rd,Bool.false_eq_true,ite_false,ite_true] at stop
      cases stop
      have b := h.inspectWrite o
      rw [rd,ite_eq_right (by decide)] at b
      exact start.trans (.plain ((iovWriteInspect h o).trans (iovnoReader b.toPath o)))
    | true =>
      by_cases zero : asked = 0
      · subst asked
        simp only [rd,ite_true] at stop
        cases stop
        have b := h.inspectWrite o
        rw [ite_eq_left rd] at b
        have c := b.writeCount o
        rw [ite_eq_left rfl] at c
        exact start.trans (.plain ((iovWriteCount h o rd).trans (iovwriteZero c.toPath o)))
      by_cases fit : used r k d + amount asked ≤ 4096
      · unfold used at fit; simp only [rd,zero,fit,ite_true,ite_false] at stop; cases stop
      unfold used at fit
      simp only [rd,zero,fit,ite_false,ite_true] at stop
      cases stop
      have b := h.inspectSpace o rd zero space bound
      rw [ite_eq_right (show ¬ used r k d + amount asked ≤ 4096 from fit)] at b
      exact start.trans (.plain ((iovWriteCheck h o rd zero space bound fit).trans (iovnoRoom b.toPath o)))

end ScalarFrames

end JobChannel.HTTPS.Agent.Low
