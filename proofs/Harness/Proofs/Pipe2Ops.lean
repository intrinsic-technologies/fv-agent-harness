import Harness.Proofs.IoBytes
import Harness.Proofs.IoLoad
import X86Proofs.Instructions.Sub.Generated.Imm32.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import Harness.Proofs.FdConfinement
import Harness.Proofs.TrapOps
import Harness.Proofs.CopySave
import Harness.Proofs.TransferAddressOps
import X86Proofs.Instructions.Test.Generated.Imm32.Triple
import X86Proofs.Instructions.Adc.Generated.Imm8.Triple
import X86Proofs.Instructions.Sbb.Generated.Imm8.Triple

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

structure IoSaved (r : KernelRun) (k l : Nat) (root pc ret : Word) : Prop where
  dest : Reached r l root pc
  flow : Flow r k l (StackPart (reg (stage r k) 4))
  words : Words (r.state l).cpu.external (reg (stage r k) 4 - 48) (readStack r k ret).tail
  pos : reg (stage r l) 4 = reg (stage r k) 4 - 48
  bp : reg (stage r l) 5 = reg (stage r k) 4 - 8
  regs : ∀ j, j ≠ 4 → j ≠ 5 → reg (stage r l) j = reg (stage r k) j

theorem ioSave (o : Ordinary r) (a : Entering r k root p ret 6)
    (b0 : Slice p [0x55]) (b1 : Slice (p+1) [0x48,0x89,0xe5])
    (b2 : Slice (p+1+3) [0x41,0x57]) (b3 : Slice (p+1+3+2) [0x41,0x56])
    (b4 : Slice (p+1+3+2+2) [0x41,0x55]) (b5 : Slice (p+1+3+2+2+2) [0x41,0x54])
    (b6 : Slice (p+1+3+2+2+2+2) [0x53]) :
    IoSaved r k (k+7) root (p+13) ret := by
  have s0 := a.stack
  have h0 : Pushed r k root (p+1) (reg (stage r k) 4 - 8)
      (reg (stage r k) 5) :=
    push o a.dest rfl s0.free.fst 0x55
      (by unfold PushOpcode; decide) b0
  have s1 := s0.push h0
  have h1 := mov64RRStep o h0.dest 0x48 0xe5 (by decide) rfl b1
  have s2 := s1.still h1.still (h1.other 4 (by decide))
  have h2 : Pushed r (k+2) root (p+1+3+2) (reg (stage r (k+2)) 4 - 8)
      (reg (stage r (k+2)) 15) :=
    pushHi o h1.dest rfl s2.free.fst 0x57
      (by unfold PushOpcode; decide) b2
  have s3 := s2.push h2
  rw [h1.other 15 (by decide),
      h0.regs 15 (by decide)] at s3
  have h3 : Pushed r (k+3) root (p+1+3+2+2) (reg (stage r (k+3)) 4 - 8)
      (reg (stage r (k+3)) 14) :=
    pushHi o h2.dest rfl s3.free.fst 0x56
      (by unfold PushOpcode; decide) b3
  have s4 := s3.push h3
  rw [h2.regs 14 (by decide),
      h1.other 14 (by decide),
      h0.regs 14 (by decide)] at s4
  have h4 : Pushed r (k+4) root (p+1+3+2+2+2) (reg (stage r (k+4)) 4 - 8)
      (reg (stage r (k+4)) 13) :=
    pushHi o h3.dest rfl s4.free.fst 0x55
      (by unfold PushOpcode; decide) b4
  have s5 := s4.push h4
  rw [h3.regs 13 (by decide),
      h2.regs 13 (by decide),
      h1.other 13 (by decide),
      h0.regs 13 (by decide)] at s5
  have h5 : Pushed r (k+5) root (p+1+3+2+2+2+2) (reg (stage r (k+5)) 4 - 8)
      (reg (stage r (k+5)) 12) :=
    pushHi o h4.dest rfl s5.free.fst 0x54
      (by unfold PushOpcode; decide) b5
  have s6 := s5.push h5
  rw [h4.regs 12 (by decide),
      h3.regs 12 (by decide),
      h2.regs 12 (by decide),
      h1.other 12 (by decide),
      h0.regs 12 (by decide)] at s6
  have h6 : Pushed r (k+6) root (p+1+3+2+2+2+2+1) (reg (stage r (k+6)) 4 - 8)
      (reg (stage r (k+6)) 3) :=
    push o h5.dest rfl s6.free.fst 0x53
      (by unfold PushOpcode; decide) b6
  have s7 := s6.push h6
  rw [h5.regs 3 (by decide),
      h4.regs 3 (by decide),
      h3.regs 3 (by decide),
      h2.regs 3 (by decide),
      h1.other 3 (by decide),
      h0.regs 3 (by decide)] at s7

  obtain ⟨p0,bnd1⟩ := Transfer.pushAt (sp := reg (stage r k) 4) h0 (Nat.le_refl _)
  obtain ⟨p2,bnd3⟩ := Transfer.pushAt h2 (by rw [h1.other 4 (by decide)]; exact bnd1 :
    (reg (stage r (k+2)) 4).toNat ≤ (reg (stage r k) 4).toNat)
  obtain ⟨p3,bnd4⟩ := Transfer.pushAt h3 bnd3
  obtain ⟨p4,bnd5⟩ := Transfer.pushAt h4 bnd4
  obtain ⟨p5,bnd6⟩ := Transfer.pushAt h5 bnd5
  have p6 := (Transfer.pushAt h6 bnd6).1
  have front := ((p0.trans (.plain h1.still)).trans (p2.trans p3)).trans
    ((p4.trans p5).trans p6)
  have pos : reg (stage r (k+7)) 4 = reg (stage r k) 4 - 48 := by
    rw [h6.ptr,h5.ptr,h4.ptr,h3.ptr,h2.ptr,h1.other 4 (by decide),h0.ptr]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  have reached : Reached r (k+7) root (p+13) := by
    have loc : p+1+3+2+2+2+2+1 = p+13 := by
      simp only [BitVec.add_assoc]
      exact congrArg (p + ·) (by decide)
    rw [←loc]
    exact h6.dest
  refine ⟨reached,front,?_,pos,?_,?_⟩
  · rw [←pos]
    exact s7.words
  · rw [h6.regs 5 (by decide),h5.regs 5 (by decide),h4.regs 5 (by decide),
        h3.regs 5 (by decide),h2.regs 5 (by decide)]
    exact h1.val.trans h0.ptr
  · intro j js jb
    rw [h6.regs j js,h5.regs j js,h4.regs j js,h3.regs j js,h2.regs j js,h1.other j jb,h0.regs j js]

theorem ioRestore {entry : Nat} (o : Ordinary r) (h : Reached r k root p)
    (pos : reg (stage r k) 4 = reg (stage r entry) 4 - 48)
    (cells : Words (r.state k).cpu.external (reg (stage r entry) 4 - 48) (readStack r entry ret).tail)
    (low : ret.toNat < 2^32)
    (b1 : Slice p [0x5b]) (b2 : Slice (p+1) [0x41,0x5c])
    (b3 : Slice (p+1+2) [0x41,0x5d]) (b4 : Slice (p+1+2+2) [0x41,0x5e])
    (b5 : Slice (p+1+2+2+2) [0x41,0x5f]) (b6 : Slice (p+1+2+2+2+2) [0x5d])
    (b7 : Slice (p+1+2+2+2+2+1) [0xc3]) :
    Unwound r entry k (k+7) root ret (reg (stage r k) 0) := by
  have w1 := cells
  simp only [readStack,List.tail_cons] at w1
  have h1 := pop o h pos w1.first 0x5b (by unfold PopOpcode; decide) (by decide) b1
  have w2 := w1.shift h1.below
  have h2 := popHi o h1.dest h1.ptr w2.first 0x5c (by unfold PopOpcode; decide) (by decide) b2
  have w3 := w2.shift h2.below
  have h3 := popHi o h2.dest h2.ptr w3.first 0x5d (by unfold PopOpcode; decide) (by decide) b3
  have w4 := w3.shift h3.below
  have h4 := popHi o h3.dest h3.ptr w4.first 0x5e (by unfold PopOpcode; decide) (by decide) b4
  have w5 := w4.shift h4.below
  have h5 := popHi o h4.dest h4.ptr w5.first 0x5f (by unfold PopOpcode; decide) (by decide) b5
  have w6 := w5.shift h5.below
  have h6 := pop o h5.dest h5.ptr w6.first 0x5d (by unfold PopOpcode; decide) (by decide) b6
  have w7 := w6.shift h6.below

  have retStep := leave o h6.dest h6.ptr w7.first low b7
  refine ⟨((((((h1.still.trans h2.still).trans h3.still).trans h4.still).trans h5.still).trans h6.still).trans retStep.still),retStep.dest,?_,?_,?_⟩
  · rw [retStep.val]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r entry) 4 + ·) (by decide)
  · rw [retStep.other 0 (by decide),
      h6.regs 0 (by decide) (by decide),
      h5.regs 0 (by decide) (by decide),
      h4.regs 0 (by decide) (by decide),
      h3.regs 0 (by decide) (by decide),
      h2.regs 0 (by decide) (by decide),
      h1.regs 0 (by decide) (by decide)]
  · intro j good ne
    have split : ∀ j : BitVec 5, callee j → j ≠ 4 →
        j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by decide
    rcases split j good ne with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [retStep.other 3 (by decide),
        h6.regs 3 (by decide) (by decide),
        h5.regs 3 (by decide) (by decide),
        h4.regs 3 (by decide) (by decide),
        h3.regs 3 (by decide) (by decide),
        h2.regs 3 (by decide) (by decide)]
      exact h1.val
    · rw [retStep.other 5 (by decide)]
      exact h6.val
    · rw [retStep.other 12 (by decide),
        h6.regs 12 (by decide) (by decide),
        h5.regs 12 (by decide) (by decide),
        h4.regs 12 (by decide) (by decide),
        h3.regs 12 (by decide) (by decide)]
      exact h2.val
    · rw [retStep.other 13 (by decide),
        h6.regs 13 (by decide) (by decide),
        h5.regs 13 (by decide) (by decide),
        h4.regs 13 (by decide) (by decide)]
      exact h3.val
    · rw [retStep.other 14 (by decide),
        h6.regs 14 (by decide) (by decide),
        h5.regs 14 (by decide) (by decide)]
      exact h4.val
    · rw [retStep.other 15 (by decide),
        h6.regs 15 (by decide) (by decide)]
      exact h5.val

theorem ioRebase {entry : Nat} {v : Word} (e : Unwound r entry k l root ret v)
    (f : Flow r entry k P) : SyscallResult r entry l root ret (reg (stage r entry) 4) v P :=
  ⟨e.dest,e.ptr,e.answer,e.saved,f.trans (.plain e.steps)⟩

theorem ioWords {entry : Nat} {vs : List Word}
    (w : Words (r.state entry).cpu.external sp vs) (f : Flow r entry k (StackPart sp)) :
    Words (r.state k).cpu.external sp vs :=
  w.above fun x ge hi => f.frame x (.inl hi) (fun hit => Nat.not_lt_of_ge ge hit.2)

theorem ioWiden {a : Word} (f : Flow r k l (StackPart a)) (le : a.toNat ≤ sp.toNat) :
    Flow r k l (StackPart sp) :=
  f.allow fun _ x => ⟨x.1,Nat.lt_of_lt_of_le x.2 le⟩

theorem ioSub32 (o : Ordinary r) (h : Reached r k root p)
    (imm : BitVec 32) (part : Slice p (0x48 :: 0x81 :: 0xec :: immBytes 32 imm)) :
    Changed r k root (p+7) 4 (reg (stage r k) 4 - imm.signExtend 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+7)
    (sub_r64_imm32_effect_step p 0x48 0xec imm (by decide) rfl rfl)
    (sub_r64_imm32_effect_exact p 0x48 0xec imm (by decide) rfl rfl)
    h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem ioAdd32 (o : Ordinary r) (h : Reached r k root p)
    (imm : BitVec 32) (part : Slice p (0x48 :: 0x81 :: 0xc4 :: immBytes 32 imm)) :
    Changed r k root (p+7) 4 (reg (stage r k) 4 + imm.signExtend 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+7)
    (add_r64_imm32_effect_step p 0x48 0xc4 imm (by decide) rfl rfl)
    (add_r64_imm32_effect_exact p 0x48 0xc4 imm (by decide) rfl rfl)
    h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem ioSub8 (o : Ordinary r) (h : Reached r k root p)
    (imm : BitVec 8) (part : Slice p (0x48 :: 0x83 :: 0xec :: immBytes 8 imm)) :
    Changed r k root (p+4) 4 (reg (stage r k) 4 - imm.signExtend 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+4)
    (sub_r64_imm8_effect_step p 0x48 0xec imm (by decide) rfl rfl)
    (sub_r64_imm8_effect_exact p 0x48 0xec imm (by decide) rfl rfl)
    h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

def freeBit (m : Ram) (i : Nat) : Bool :=
  decide ((memLoad m (num (0x211d60 + 24*i)) 32).toNat < 1)

def freeCount (m : Ram) : Nat → Nat
  | 0 => 0
  | i+1 => freeCount m i + (freeBit m i).toNat

theorem freeCount_le (m : Ram) (i : Nat) : freeCount m i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [freeCount]
    cases freeBit m j <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem freeBit_iff (m : Ram) (i : Fin 128) : freeBit m i.val = true ↔ ofileRefs m i = 0 := by
  unfold freeBit ofileRefs ofileAddr
  rw [decide_eq_true_eq]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    change _ = 0
    omega
  · intro h
    rw [h]
    decide

def countOffset (i : Nat) : Word := num (2^64-3072 + 24*i)

private theorem countAddr (i : Fin 128) : countOffset i.val + 0x212960 = ofileAddr i := by
  change num _ + num 0x212960 = num _
  rw [num_add]
  have eq : 2^64 - 3072 + 24*i.val + 0x212960 = 2^64 + (0x211d60 + 24*i.val) := by omega
  rw [eq,←num_add,show num (2^64) = 0#64 from rfl,BitVec.zero_add]

private theorem countNext (i : Nat) : countOffset i + 24 = countOffset (i+1) := by
  change num _ + num 24 = num _
  rw [num_add]
  congr 1

private theorem countEnd (i : Nat) (hi : i ≤ 128) : countOffset i = 0 ↔ i = 128 := by
  constructor
  · intro eq
    by_cases lt : i < 128
    · have h := congrArg BitVec.toNat eq
      unfold countOffset num at h
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
      change _ = 0 at h
      omega
    · omega
  · rintro rfl
    rfl

private theorem countAdc (o : Ordinary r) (h : Reached r k root 0x2023d7)
    (c : Bool) (cf : (flags (stage r k)).CF = c) :
    Changed r k root 0x2023da 1
      ((lo (stage r k) 1 + 0 + BitVec.ofNat 32 c.toNat).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2023da
    (adc_r32_imm8_effect_step 0x2023d7 0xd1 0 c rfl rfl)
    (adc_r32_imm8_effect_exact 0x2023d7 0xd1 0 c rfl rfl)
    ⟨h.pc,cf⟩ b2023d7 rfl rfl
  exact Fetched.change step o e.writes fun j ne => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem countAdd (o : Ordinary r) (h : Reached r k root 0x2023da) :
    Changed r k root 0x2023de 0 (reg (stage r k) 0 + 24) ∧
    cc (stage r (k+1)) 5 = !(reg (stage r k) 0 + 24 == 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2023de
    (add_r64_imm8_effect_step 0x2023da 0x48 0xc0 24 (by decide) rfl rfl)
    (add_r64_imm8_effect_exact 0x2023da 0x48 0xc0 24 (by decide) rfl rfl)
    h.pc b2023da rfl rfl
  refine ⟨Fetched.change step o e.writes (fun j ne => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl),?_⟩
  have hf : flags (stage r (k+1)) = (addSpec (reg (stage r k) 0) 24).2 := by
    rw [(Fetched.result step o).next o]
    exact exactFlags e.flags
  rw [cc,hf,condHolds_5]
  rfl

private theorem adcCount (m : Ram) (i : Nat) (hi : i < 128) :
    (((num (freeCount m i)).setWidth 32 + 0 + BitVec.ofNat 32 (freeBit m i).toNat).setWidth 64)
      = num (freeCount m (i+1)) := by
  have le := freeCount_le m i
  apply BitVec.eq_of_toNat_eq
  unfold num
  rw [freeCount]
  cases freeBit m i <;>
    simp only [Bool.toNat_false,Bool.toNat_true,BitVec.toNat_setWidth,BitVec.toNat_add,
      BitVec.toNat_ofNat,show (0 : BitVec 32).toNat = 0 from rfl] <;> omega

structure CountCut (r : KernelRun) (k l : Nat) (root : Word) (i : Nat) : Prop where
  dest : Reached r l root (if i = 128 then 0x2023e0 else 0x2023d0)
  off : reg (stage r l) 0 = countOffset i
  total : reg (stage r l) 1 = num (freeCount (r.state k).cpu.external i)
  kept : ∀ j, j ≠ 0 → j ≠ 1 → reg (stage r l) j = reg (stage r k) j
  still : Still r k l

theorem pipeCreate_count (o : Ordinary r) (h : Reached r k root 0x2023c0)
    (live : LiveTables (r.state k).cpu.external) (i : Nat) (hi : i ≤ 128) :
    CountCut r k (k+3+4*i) root i := by
  induction i with
  | zero =>
    have a : Changed r k root 0x2023c2 1 0 := xor32SelfStep o h 0xc9 rfl rfl b2023c0
    have b : Changed r (k+1) root 0x2023c9 0 (countOffset 0) :=
      mov64Imm32Step o a.dest 0x48 0xc0 (by decide) rfl rfl 0xfffff400 b2023c2
    have c := Transfer.alignCopy o b.dest b2023c9
    refine ⟨c.dest,(c.regs 0).trans b.val,(c.regs 1).trans ((b.other 1 (by decide)).trans a.val),
      ?_,(a.still.trans b.still).trans c.still⟩
    intro j j0 j1
    exact (c.regs j).trans ((b.other j j0).trans (a.other j j1))
  | succ i ih =>
    have lt : i < 128 := by omega
    let idx : Fin 128 := ⟨i,lt⟩
    let u := k+3+4*i
    have prev := ih (by omega)
    have loc : Reached r u root 0x2023d0 := by
      have s := prev.dest
      rw [ite_eq_right (by omega)] at s
      exact s
    have bd := ofileAddr_bounds idx
    have rd := live.flow (P := fun _ => False) (.plain prev.still)
    have addr : (AddrMode.base 0 (.d32 0x212960)).addr (stage r u) 0x2023d7 = ofileAddr idx := by
      change reg (stage r u) 0 + 0x212960 = _
      rw [prev.off]
      exact countAddr idx
    obtain ⟨a,f⟩ := cmpMem32LowStep o loc (.base 0 (.d32 0x212960)) (by decide) rfl rfl 1
      b2023d0 addr (rd.backed (by omega) (by omega))
    have carry : (flags (stage r (u+1))).CF = freeBit (r.state k).cpu.external i := by
      rw [f,stillMemLoadEq prev.still _ _ (by omega)]
      rfl
    have b := countAdc o a.dest _ carry
    obtain ⟨c,z⟩ := countAdd o b.dest
    have next : reg (stage r (u+2)) 0 + 24 = countOffset (i+1) := by
      rw [b.other 0 (by decide),a.regs,prev.off,countNext]
    rw [next] at z
    have d := cond8 o c.dest 5 0xf0 _ z b2023de (by decide)
    rw [show k+3+4*(i+1) = u+4 by unfold u; omega]
    refine ⟨?_,(d.regs 0).trans (c.val.trans next),?_,?_,
      prev.still.trans (((a.still.trans b.still).trans c.still).trans d.still)⟩
    · have endAt := d.dest
      by_cases last : i+1 = 128
      · rw [ite_eq_left last]
        rw [(countEnd _ hi).mpr last,beq_self_eq_true] at endAt
        exact endAt
      · rw [ite_eq_right last]
        rw [beq_eq_false_iff_ne.mpr (fun e => last ((countEnd _ hi).mp e))] at endAt
        exact endAt
    · rw [d.regs,c.other 1 (by decide),b.val,lo,a.regs,prev.total]
      exact adcCount _ i lt
    · intro j j0 j1
      rw [d.regs,c.other j j0,b.other j j1,a.regs,prev.kept j j0 j1]

theorem pipeCreate_insufficient (o : Ordinary r) (h : Reached r k root 0x2023c0)
    (live : LiveTables (r.state k).cpu.external)
    (top : Contains (r.state k).cpu.external (reg (stage r k) 4) ret) (low : ret.toNat < 2^32)
    (few : freeCount (r.state k).cpu.external 128 < 2) :
    SyscallResult r k (k+519) root ret (reg (stage r k) 4) 0xffffffffffffffe8 (fun _ => False) := by
  have cut := pipeCreate_count o h live 128 (by decide)
  have a : Changed r (k+515) root 0x2023e7 0 0xffffffffffffffe8 :=
    mov64Imm32Step o cut.dest 0x48 0xc0 (by decide) rfl rfl 0xffffffe8 b2023e0
  obtain ⟨b,f⟩ := cmp32Imm8Step o a.dest 0xf9 2 rfl rfl b2023e7
  have jb : cc (stage r (k+517)) 2 = true := by
    rw [cc,f,condHolds_2,Refine.cmpSpec_CF]
    change decide (((reg (stage r (k+516)) 1).setWidth 32).toNat < 2) = true
    rw [a.other 1 (by decide),cut.total,num,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : freeCount (r.state k).cpu.external 128 < 2^64),
        Nat.mod_eq_of_lt (by omega),decide_eq_true few]
  have c := cond32 o b.dest 2 0x128 true jb b2023ea (by decide)
  have st := cut.still.trans ((a.still.trans b.still).trans c.still)
  have keep (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) :
      reg (stage r (k+518)) j = reg (stage r k) j := by
    rw [c.regs,b.regs,a.other j j0,cut.kept j j0 j1]
  have d := leave o c.dest (keep 4 (by decide) (by decide)) (top.move st.frame) low b202518
  refine ⟨d.dest,d.val,?_,?_,.plain (st.trans d.still)⟩
  · rw [d.other 0 (by decide),c.regs,b.regs,a.val]
  · intro j hj ne
    have j0 : j ≠ 0 := by intro e; subst j; exact absurd hj (by decide)
    have j1 : j ≠ 1 := by intro e; subst j; exact absurd hj (by decide)
    exact (d.other j ne).trans (keep j j0 j1)

private theorem testUsed (o : Ordinary r) (h : Reached r k root 0x202449) :
    Retained r k root 0x20244c ∧
    cc (stage r (k+1)) 5 = !(lo (stage r k) 10 == 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20244c
    (test_r32_r32_rex_effect_step 0x202449 0x45 0xd2 (by decide) rfl)
    (test_r32_r32_rex_effect_exact 0x202449 0x45 0xd2 (by decide) rfl)
    h.pc b202449 rfl rfl
  have zero : (flags t).ZF = ((lo (stage r k) 10 &&& lo (stage r k) 10) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 5 = _
  rw [cc,condHolds_5,zero,BitVec.and_self]

structure PipeInspect (r : KernelRun) (k l : Nat) (root : Word) (slot : Fin 16) : Prop where
  dest : Reached r l root (if pipeUsed (r.state k).cpu.external slot = 0 then 0x20244e else 0x20242e)
  off : reg (stage r l) 11 = num (4120*slot.val)
  used : reg (stage r l) 10 = (pipeUsed (r.state k).cpu.external slot).setWidth 64
  kept : ∀ j, j ≠ 10 → j ≠ 11 → reg (stage r l) j = reg (stage r k) j
  still : Still r k l

theorem pipeCreate_inspect (o : Ordinary r) (h : Reached r k root 0x20243b)
    (live : LiveTables (r.state k).cpu.external) (slot : Fin 16) (idx : reg (stage r k) 9 = num slot.val) :
    PipeInspect r k (k+4) root slot := by
  have a : Changed r k root 0x202442 11
      (BitVec.ofInt 64 ((reg (stage r k) 9).toInt * ((0x1018#32).signExtend 64).toInt)) :=
    imul64Imm32Step o h 0x4d 0xd9 (by decide) rfl 0x1018 b20243b
  have off : reg (stage r (k+1)) 11 = num (4120*slot.val) := by
    rw [a.val,idx,pipe_imul_stride]
  have eq : (AddrMode.base 11 (.d32 0x212960)).addr (stage r (k+1)) 0x202449 = pipeAddr slot := by
    change reg (stage r (k+1)) 11 + BitVec.ofNat 64 (0x212960+0) = _
    rw [off,pipe_field_addr slot 0 (by decide),BitVec.add_zero]
  have bd := pipeAddr_bounds slot
  have next := live.flow (P := fun _ => False) (.plain a.still)
  have b : Changed r (k+1) root 0x202449 10
      ((memLoad (r.state (k+1)).cpu.external (pipeAddr slot) 32).setWidth 64) :=
    ioLoad32 o a.dest 0x45 (by decide) 2 (.base 11 (.d32 0x212960)) (by decide) rfl rfl b202442 eq
      (next.backed (by omega) (by omega))
  have used : reg (stage r (k+2)) 10 = (pipeUsed (r.state k).cpu.external slot).setWidth 64 := by
    rw [b.val,stillMemLoadEq a.still _ _ (by omega)]; rfl
  obtain ⟨c,z⟩ := testUsed o b.dest
  rw [lo,used,lo_of_setWidth64] at z
  have d := cond8 o c.dest 5 0xe0 _ z b20244c (by decide)
  refine ⟨?_,?_,?_,?_,((a.still.trans b.still).trans c.still).trans d.still⟩
  · have loc := d.dest
    by_cases eq : pipeUsed (r.state k).cpu.external slot = 0
    · rw [ite_eq_left eq]; rw [eq,beq_self_eq_true] at loc; exact loc
    · rw [ite_eq_right eq]; rw [beq_eq_false_iff_ne.mpr eq] at loc; exact loc
  · rw [d.regs,c.regs,b.other 11 (by decide),off]
  · rw [d.regs,c.regs,used]
  · intro j j10 j11; rw [d.regs,c.regs,b.other j j10,a.other j j11]

structure PipePrefix (r : KernelRun) (k l : Nat) (root : Word) (i : Nat) : Prop where
  dest : Reached r l root (if i = 16 then 0x202512 else 0x20243b)
  idx : reg (stage r l) 9 = num i
  kept : ∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → reg (stage r l) j = reg (stage r k) j
  still : Still r k l

theorem pipeCreate_skip (o : Ordinary r) (h : Reached r k root 0x20243b)
    (live : LiveTables (r.state k).cpu.external) (start : reg (stage r k) 9 = 0)
    (n : Nat) (hi : n ≤ 16)
    (occupied : ∀ i : Fin 16, i.val < n → pipeUsed (r.state k).cpu.external i ≠ 0) :
    PipePrefix r k (k+7*n) root n := by
  induction n with
  | zero => exact ⟨h,start,fun _ _ _ _ => rfl,⟨Nat.le_refl _,fun _ lo hi => by omega,fun _ lo hi => by omega,.refl⟩⟩
  | succ i ih =>
    let slot : Fin 16 := ⟨i,by omega⟩
    let v := k+7*i
    have pre := ih (by omega) (fun j lt => occupied j (by omega))
    have beginAt : Reached r v root 0x20243b := by
      have e := pre.dest; rw [ite_eq_right (by omega)] at e; exact e
    have scan := pipeCreate_inspect o beginAt (live.flow (P := fun _ => False) (.plain pre.still)) slot pre.idx
    have ne : pipeUsed (r.state v).cpu.external slot ≠ 0 := by
      have bd := pipeAddr_bounds slot
      unfold pipeUsed
      rw [stillMemLoadEq pre.still _ _ (by omega)]
      exact occupied slot (Nat.lt_succ_self _)
    have loc := scan.dest
    rw [ite_eq_right ne] at loc
    have inc : Changed r (v+4) root 0x202431 9 (reg (stage r (v+4)) 9 + 1) :=
      inc64Step o loc 0x49 0xc1 (by decide) rfl rfl b20242e
    have next : reg (stage r (v+5)) 9 = num (i+1) := by
      rw [inc.val,scan.kept 9 (by decide) (by decide),pre.idx,←num_add]; rfl
    obtain ⟨cmp,f⟩ := cmp64Imm8Step o inc.dest 0x49 0xf9 16 (by decide) rfl rfl b202431
    have z : cc (stage r (v+6)) 4 = (num (i+1) == 16) := by
      rw [cc,f,condHolds_4,cmpSpec_ZF]
      change (reg (stage r (v+5)) 9 == 16) = _
      rw [next]
    have jmp := cond32 o cmp.dest 4 0xd7 _ z b202435 (by decide)
    rw [show k+7*(i+1) = v+7 by unfold v; omega]
    refine ⟨?_,?_,?_,pre.still.trans (((scan.still.trans inc.still).trans cmp.still).trans jmp.still)⟩
    · have last := jmp.dest
      by_cases eq : i+1 = 16
      · rw [ite_eq_left eq]; rw [eq] at last; exact last
      · have neq : num (i+1) ≠ 16 := by
          intro same
          have val := congrArg BitVec.toNat same
          rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at val
          exact eq val
        rw [ite_eq_right eq]; rw [beq_eq_false_iff_ne.mpr neq] at last; exact last
    · rw [jmp.regs,cmp.regs,next]
    · intro j j9 j10 j11
      rw [jmp.regs,cmp.regs,inc.other j j9,scan.kept j j10 j11,pre.kept j j9 j10 j11]

theorem pipeCreate_first_free (o : Ordinary r) (h : Reached r k root 0x20243b)
    (live : LiveTables (r.state k).cpu.external) (start : reg (stage r k) 9 = 0)
    (slot : Fin 16) (free : pipeUsed (r.state k).cpu.external slot = 0)
    (occupied : ∀ i : Fin 16, i.val < slot.val → pipeUsed (r.state k).cpu.external i ≠ 0) :
    let l := k + 7*slot.val + 4
    Reached r l root 0x20244e ∧ Still r k l ∧ reg (stage r l) 9 = num slot.val ∧
    reg (stage r l) 10 = 0 ∧ reg (stage r l) 11 = num (4120*slot.val) ∧
    ∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → reg (stage r l) j = reg (stage r k) j := by
  have pre := pipeCreate_skip o h live start slot.val (by omega) occupied
  have loc := pre.dest
  rw [ite_eq_right (by omega)] at loc
  have scan := pipeCreate_inspect o loc (live.flow (P := fun _ => False) (.plain pre.still)) slot pre.idx
  have bd := pipeAddr_bounds slot
  have eq : pipeUsed (r.state (k+7*slot.val)).cpu.external slot = 0 := by
    unfold pipeUsed; rw [stillMemLoadEq pre.still _ _ (by omega)]; exact free
  have dest := scan.dest
  rw [ite_eq_left eq] at dest
  exact ⟨dest,pre.still.trans scan.still,(scan.kept 9 (by decide) (by decide)).trans pre.idx,
    by rw [scan.used,eq]; rfl,scan.off,fun j j9 j10 j11 =>
      (scan.kept j j10 j11).trans (pre.kept j j9 j10 j11)⟩

def createStack (r : KernelRun) (k : Nat) (ret : Word) : List Word :=
  [reg (stage r k) 3,reg (stage r k) 14,reg (stage r k) 15,reg (stage r k) 5,ret]

structure CreateFrame (r : KernelRun) (k l : Nat) (root pc ret : Word) : Prop where
  dest : Reached r l root pc
  image : Words (r.state l).cpu.external (reg (stage r k) 4 - 32) (createStack r k ret)
  ptr : reg (stage r l) 4 = reg (stage r k) 4 - 32
  r12 : reg (stage r l) 12 = reg (stage r k) 12
  r13 : reg (stage r l) 13 = reg (stage r k) 13

private theorem createSave (o : Ordinary r) (a : Entering r k root 0x2023f0 ret 4) :
    CreateFrame r k (k+5) root 0x2023f9 ret ∧ Flow r k (k+5) (StackPart (reg (stage r k) 4)) ∧
    ∀ j, j ≠ 4 → j ≠ 5 → reg (stage r (k+5)) j = reg (stage r k) j := by
  have s0 := a.stack
  have h0 : Pushed r k root (0x2023f0+1) (reg (stage r k) 4 - 8)
      (reg (stage r k) 5) :=
    push o a.dest rfl s0.free.fst 0x55
      (by unfold PushOpcode; decide) b2023f0
  have s1 := s0.push h0
  have h1 := mov64RRStep o h0.dest 0x48 0xe5 (by decide) rfl b2023f1
  have s2 := s1.still h1.still (h1.other 4 (by decide))
  have h2 : Pushed r (k+2) root (0x2023f0+1+3+2) (reg (stage r (k+2)) 4 - 8)
      (reg (stage r (k+2)) 15) :=
    pushHi o h1.dest rfl s2.free.fst 0x57
      (by unfold PushOpcode; decide) b2023f4
  have s3 := s2.push h2
  rw [h1.other 15 (by decide),
      h0.regs 15 (by decide)] at s3
  have h3 : Pushed r (k+3) root (0x2023f0+1+3+2+2) (reg (stage r (k+3)) 4 - 8)
      (reg (stage r (k+3)) 14) :=
    pushHi o h2.dest rfl s3.free.fst 0x56
      (by unfold PushOpcode; decide) b2023f6
  have s4 := s3.push h3
  rw [h2.regs 14 (by decide),
      h1.other 14 (by decide),
      h0.regs 14 (by decide)] at s4
  have h4 : Pushed r (k+4) root (0x2023f0+1+3+2+2+1) (reg (stage r (k+4)) 4 - 8)
      (reg (stage r (k+4)) 3) :=
    push o h3.dest rfl s4.free.fst 0x53
      (by unfold PushOpcode; decide) b2023f8
  have s5 := s4.push h4
  rw [h3.regs 3 (by decide),
      h2.regs 3 (by decide),
      h1.other 3 (by decide),
      h0.regs 3 (by decide)] at s5

  obtain ⟨p0,bnd1⟩ := Transfer.pushAt (sp := reg (stage r k) 4) h0 (Nat.le_refl _)
  obtain ⟨p2,bnd3⟩ := Transfer.pushAt h2 (by rw [h1.other 4 (by decide)]; exact bnd1 :
    (reg (stage r (k+2)) 4).toNat ≤ (reg (stage r k) 4).toNat)
  obtain ⟨p3,bnd4⟩ := Transfer.pushAt h3 bnd3
  have p4 := (Transfer.pushAt h4 bnd4).1
  have front := ((p0.trans (.plain h1.still)).trans (p2.trans p3)).trans p4
  have pos : reg (stage r (k+5)) 4 = reg (stage r k) 4 - 32 := by
    rw [h4.ptr,h3.ptr,h2.ptr,h1.other 4 (by decide),h0.ptr]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  have keep (j : BitVec 5) (js : j ≠ 4) (jb : j ≠ 5) : reg (stage r (k+5)) j = reg (stage r k) j := by
    rw [h4.regs j js,h3.regs j js,h2.regs j js,h1.other j jb,h0.regs j js]
  refine ⟨⟨h4.dest,?_,pos,keep 12 (by decide) (by decide),keep 13 (by decide) (by decide)⟩,front,keep⟩
  rw [←pos]; exact s5.words

theorem pipeCreate_unwind {entry : Nat} (o : Ordinary r)
    (f : CreateFrame r entry k root 0x202512 ret) (low : ret.toNat < 2^32) :
    Unwound r entry k (k+5) root ret (reg (stage r k) 0) := by
  have w1 := f.image
  unfold createStack at w1
  have h1 := pop o f.dest f.ptr w1.first 0x5b (by unfold PopOpcode; decide) (by decide) b202512
  have w2 := w1.shift h1.below
  have h2 := popHi o h1.dest h1.ptr w2.first 0x5e (by unfold PopOpcode; decide) (by decide) b202513
  have w3 := w2.shift h2.below
  have h3 := popHi o h2.dest h2.ptr w3.first 0x5f (by unfold PopOpcode; decide) (by decide) b202515
  have w4 := w3.shift h3.below
  have h4 := pop o h3.dest h3.ptr w4.first 0x5d (by unfold PopOpcode; decide) (by decide) b202517
  have w5 := w4.shift h4.below
  have retStep := leave o h4.dest h4.ptr w5.first low b202518
  refine ⟨((((h1.still.trans h2.still).trans h3.still).trans h4.still).trans retStep.still),retStep.dest,?_,?_,?_⟩
  · rw [retStep.val]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r entry) 4 + ·) (by decide)
  · rw [retStep.other 0 (by decide),h4.regs 0 (by decide) (by decide),h3.regs 0 (by decide) (by decide),
      h2.regs 0 (by decide) (by decide),h1.regs 0 (by decide) (by decide)]
  · intro j good ne
    have split : ∀ j : BitVec 5, callee j → j ≠ 4 →
        j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by decide
    rcases split j good ne with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [retStep.other 3 (by decide),h4.regs 3 (by decide) (by decide),h3.regs 3 (by decide) (by decide),h2.regs 3 (by decide) (by decide)]
      exact h1.val
    · rw [retStep.other 5 (by decide)]
      exact h4.val
    · rw [retStep.other 12 (by decide),h4.regs 12 (by decide) (by decide),h3.regs 12 (by decide) (by decide),h2.regs 12 (by decide) (by decide),h1.regs 12 (by decide) (by decide)]
      exact f.r12
    · rw [retStep.other 13 (by decide),h4.regs 13 (by decide) (by decide),h3.regs 13 (by decide) (by decide),h2.regs 13 (by decide) (by decide),h1.regs 13 (by decide) (by decide)]
      exact f.r13
    · rw [retStep.other 14 (by decide),h4.regs 14 (by decide) (by decide),h3.regs 14 (by decide) (by decide)]
      exact h2.val
    · rw [retStep.other 15 (by decide),h4.regs 15 (by decide) (by decide)]
      exact h3.val

structure CreateReady (r : KernelRun) (k l : Nat) (root ret : Word) : Prop where
  frame : CreateFrame r k l root 0x20243b ret
  flow : Flow r k l (StackPart (reg (stage r k) 4))
  err : reg (stage r l) 0 = 0xffffffffffffffe8
  rcx : reg (stage r l) 1 = 0x100000001
  rdx : reg (stage r l) 2 = 0x300000001
  r8 : reg (stage r l) 8 = 0x400000001
  idx : reg (stage r l) 9 = 0
  rdi : reg (stage r l) 7 = reg (stage r k) 7
  rsi : reg (stage r l) 6 = reg (stage r k) 6

private theorem createAfterCount {entry : Nat} (o : Ordinary r)
    (enter : Entering r k root 0x2023f0 ret 4) (st : Still r entry k)
    (err : reg (stage r k) 0 = 0xffffffffffffffe8)
    (keep : ∀ j, j ≠ 0 → j ≠ 1 → reg (stage r k) j = reg (stage r entry) j) :
    CreateReady r entry (k+10) root ret := by
  obtain ⟨frame,flow,regs⟩ := createSave o enter
  have d : Changed r (k+5) root 0x202403 1 0x100000001 :=
    Dispatch.mov64Imm64Step o frame.dest 0x48 0xb9 (by decide) (by unfold MovImmOpcode; decide)
      0x100000001 b2023f9
  have e : Changed r (k+6) root 0x20240d 2 0x300000001 :=
    Dispatch.mov64Imm64Step o d.dest 0x48 0xba (by decide) (by unfold MovImmOpcode; decide)
      0x300000001 b202403
  have g : Changed r (k+7) root 0x202417 8 0x400000001 :=
    Dispatch.mov64Imm64Step o e.dest 0x49 0xb8 (by decide) (by unfold MovImmOpcode; decide)
      0x400000001 b20240d
  have j : Changed r (k+8) root 0x20241a 9 0 :=
    xor32SelfRexStep o g.dest 0x45 0xc9 (by decide) rfl rfl b202417
  have z := jump8 o j.dest 0x1f b20241a (by decide)
  have tail := (((d.still.trans e.still).trans g.still).trans j.still).trans z.still
  have retain (i : BitVec 5) (i1 : i ≠ 1) (i2 : i ≠ 2) (i8 : i ≠ 8) (i9 : i ≠ 9) :
      reg (stage r (k+10)) i = reg (stage r (k+5)) i := by
    rw [z.regs,j.other i i9,g.other i i8,e.other i i2,d.other i i1]
  have image := frame.image.above (.plain tail.frame)
  unfold createStack at image
  rw [keep 4 (by decide) (by decide),keep 3 (by decide) (by decide),keep 14 (by decide) (by decide),
      keep 15 (by decide) (by decide),keep 5 (by decide) (by decide)] at image
  rw [keep 4 (by decide) (by decide)] at flow
  refine ⟨⟨z.dest,image,?_,?_,?_⟩,((Direct.Flow.plain st).trans flow).trans (.plain tail),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [retain 4 (by decide) (by decide) (by decide) (by decide),frame.ptr,keep 4 (by decide) (by decide)]
  · rw [retain 12 (by decide) (by decide) (by decide) (by decide),frame.r12,keep 12 (by decide) (by decide)]
  · rw [retain 13 (by decide) (by decide) (by decide) (by decide),frame.r13,keep 13 (by decide) (by decide)]
  · rw [retain 0 (by decide) (by decide) (by decide) (by decide),regs 0 (by decide) (by decide),err]
  · rw [z.regs,j.other 1 (by decide),g.other 1 (by decide),e.other 1 (by decide),d.val]
  · rw [z.regs,j.other 2 (by decide),g.other 2 (by decide),e.val]
  · rw [z.regs,j.other 8 (by decide),g.val]
  · rw [z.regs,j.val]
  · rw [retain 7 (by decide) (by decide) (by decide) (by decide),regs 7 (by decide) (by decide),keep 7 (by decide) (by decide)]
  · rw [retain 6 (by decide) (by decide) (by decide) (by decide),regs 6 (by decide) (by decide),keep 6 (by decide) (by decide)]

theorem pipeCreate_enter (o : Ordinary r) (a : Entering r k root 0x2023c0 ret 4)
    (live : LiveTables (r.state k).cpu.external)
    (ample : 2 ≤ freeCount (r.state k).cpu.external 128) :
    CreateReady r k (k+528) root ret := by
  have cut := pipeCreate_count o a.dest live 128 (by decide)
  have ax : Changed r (k+515) root 0x2023e7 0 0xffffffffffffffe8 :=
    mov64Imm32Step o cut.dest 0x48 0xc0 (by decide) rfl rfl 0xffffffe8 b2023e0
  obtain ⟨b,f⟩ := cmp32Imm8Step o ax.dest 0xf9 2 rfl rfl b2023e7
  have jb : cc (stage r (k+517)) 2 = false := by
    have bd := freeCount_le (r.state k).cpu.external 128
    rw [cc,f,condHolds_2,Refine.cmpSpec_CF]
    change decide (((reg (stage r (k+516)) 1).setWidth 32).toNat < 2) = false
    rw [ax.other 1 (by decide),cut.total,num,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : freeCount (r.state k).cpu.external 128 < 2^64),
        Nat.mod_eq_of_lt (by omega),decide_eq_false (Nat.not_lt.mpr ample)]
  have c := cond32 o b.dest 2 0x128 false jb b2023ea (by decide)
  have st := cut.still.trans ((ax.still.trans b.still).trans c.still)
  have keep (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) :
      reg (stage r (k+518)) j = reg (stage r k) j := by
    rw [c.regs,b.regs,ax.other j j0,cut.kept j j0 j1]
  have enter : Entering r (k+518) root 0x2023f0 ret 4 :=
    ⟨c.dest,a.stack.still st (keep 4 (by decide) (by decide)),a.low⟩
  exact createAfterCount o enter st (by rw [c.regs,b.regs,ax.val]) keep

theorem pipeUsed_stack (f : Flow r k l (StackPart sp)) (slot : Fin 16) :
    pipeUsed (r.state l).cpu.external slot = pipeUsed (r.state k).cpu.external slot := by
  have bd := pipeAddr_bounds slot
  unfold pipeUsed
  exact flowMemLoadEq f _ _ (by omega) fun i hi hit => by
    have addr := small_add (a := pipeAddr slot) (i := i) (by omega)
    have := hit.1
    omega

private theorem exhaustAfterEnter (o : Ordinary r) (enter : CreateReady r k l root ret)
    (a : Entering r k root 0x2023c0 ret 4)
    (live : LiveTables (r.state k).cpu.external)
    (full : ∀ slot : Fin 16, pipeUsed (r.state k).cpu.external slot ≠ 0) :
    SyscallResult r k (l+117) root ret (reg (stage r k) 4) 0xffffffffffffffe8
      (StackPart (reg (stage r k) 4)) := by
  have pre := pipeCreate_skip o enter.frame.dest (live.flow enter.flow) enter.idx 16 (by decide)
    (fun i _ => by rw [pipeUsed_stack enter.flow]; exact full i)
  have frame : CreateFrame r k (l+112) root 0x202512 ret :=
    ⟨pre.dest,enter.frame.image.above (.plain pre.still.frame),
      (pre.kept 4 (by decide) (by decide) (by decide)).trans enter.frame.ptr,
      (pre.kept 12 (by decide) (by decide) (by decide)).trans enter.frame.r12,
      (pre.kept 13 (by decide) (by decide) (by decide)).trans enter.frame.r13⟩
  have finish := pipeCreate_unwind o frame a.low
  have err : reg (stage r (l+112)) 0 = 0xffffffffffffffe8 :=
    (pre.kept 0 (by decide) (by decide) (by decide)).trans enter.err
  rw [err] at finish
  exact ioRebase finish (enter.flow.trans (.plain pre.still))

theorem pipeCreate_exhausted (o : Ordinary r) (a : Entering r k root 0x2023c0 ret 4)
    (live : LiveTables (r.state k).cpu.external)
    (ample : 2 ≤ freeCount (r.state k).cpu.external 128)
    (full : ∀ slot : Fin 16, pipeUsed (r.state k).cpu.external slot ≠ 0) :
    SyscallResult r k (k+645) root ret (reg (stage r k) 4) 0xffffffffffffffe8
      (StackPart (reg (stage r k) 4)) := by
  have enter := pipeCreate_enter o a live ample
  exact exhaustAfterEnter o enter a live full

private theorem ioStoreFlow {cpu : Cpu} {n : Nat} {v : BitVec n} (o : Ordinary r)
    (covered : r.Covered k)
    (h : @Store (binding r k) root (stage r k) cpu q p n v)
    (hi : p.toNat + n / 8 ≤ 0x1600000)
    (mask : ∀ j < n / 8, P (p + BitVec.ofNat 64 j)) :
    Reached r (k+1) root q ∧
    (∀ j, reg (stage r (k+1)) j = reg (stage r k) j) ∧
    Flow r k (k+1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k+1)).cpu.external[x]? = (memStore (r.state k).cpu.external p v)[x]?) := by
  letI := binding r k
  have eff : EffectAt r k root cpu q p v := h.toWriteEdge
  have step : quietResult r k cpu := eff.processor o.booted
  have after := Pipes.afterStore o.booted covered eff
  have noIss := eff.noIssue o.booted (by omega)
  have held := eff.held o covered (by omega)
  have keepOff (x : Word) (hx : Protected x) (noP : ¬ P x) :
      (r.state (k+1)).cpu.external[x]? = (r.state k).cpu.external[x]? := by
    rcases hx with low | high
    · rw [after x low]
      refine memStore_getElem?_of_ne _ _ _ _ ?_
      intro j hj eq
      exact noP (eq ▸ mask j hj)
    · exact held.ram x high
  refine ⟨step.atNext o h.ready h.pc covered, fun j => (step.next o ▸ h.regs j),
    ⟨by omega, fun j jlo jhi => by rw [show j = k by omega]; exact noIss, held.fixed,
      fun j jlo jhi x xlo noP => by rw [show j = k by omega]; exact keepOff x (.inl (by omega)) noP,
      keepOff, ?_⟩, after⟩
  intro x hx hlive
  rcases hx with low | high
  · rw [after x low]; exact memStore_isSome _ _ _ _ hlive
  · rw [held.ram x high]; exact hlive

variable {a : Word}
private theorem ioStoreEffect {op : Cpu → X86Proofs.Effect} {pre : Cpu → Prop} {bs : List UInt8}
    (o : Ordinary r) (h : Reached r k root p) (q : Word) {bits : Nat} (v : BitVec bits)
    (wr : Writable (r.state k).cpu.external a (bits / 8))
    (run : letI := binding r k; letI := fetch root;
      @StepEffect Uart.Bus _ _ _ _ (fetch root) pre (codeRange p bs) op)
    (same : letI := binding r k; letI := fetch root;
      @StepExact Uart.Bus _ _ _ _ (fetch root) pre (codeRange p bs) op)
    (ok : pre (stage r k)) (part : Slice p bs)
    (mem : (applyWrites (stage r k) (op (stage r k)).writes).external = memStore (stage r k).external a v)
    (dest : (op (stage r k)).rip = q)
    (regs : ∀ j, Component.reg j ∉ (op (stage r k)).components)
    (hi : a.toNat + bits / 8 ≤ 0x1600000)
    (mask : ∀ j < bits / 8, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root q ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? = (memStore (r.state k).cpu.external a v)[x]?) ∧
    ∃ t : Cpu, flags (stage r (k + 1)) = flags t ∧
      (letI : MemoryLayout Uart.Bus := layout; (op (stage r k)).Holds (stage r k) t) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have wr' : Writable (stage r k).external.ram a (bits / 8) := by rw [stage_ram]; exact wr
  have here := part.fetch (s := stage r k) h.code
  obtain ⟨t, step, ready, e⟩ := run (stage r k) h.ready.toReady here ok
  have eq := (same (stage r k) h.ready.toReady here ok t step).trans mem
  have st : @Store (binding r k) root (stage r k) t q a bits v :=
    ⟨⟨step, Ready.active (root := root) ready, e.rip.trans dest, eq,
      by rw [eq, store_ram],
      by rw [eq, store_quiet _ _ _ (fun _ lt => wr'.low lt)],
      e.agrees.rest⟩,
     fun j => e.agrees.agree (.reg j) (regs j) rfl⟩
  obtain ⟨hreach, hregs, hflow, hafter⟩ := ioStoreFlow o h.covered st hi mask
  have eff : EffectAt r k root t q a v := st.toWriteEdge
  have res : quietResult r k t := eff.processor o.booted
  have hfl : flags (stage r (k + 1)) = flags t := by rw [res.next o]; rfl
  exact ⟨hreach, hregs, hflow, hafter, t, hfl, e⟩

theorem ioStore32Low (o : Ordinary r) (h : Reached r k root p) (src : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (part : Slice p (0x89 :: am.modrm src :: am.tail))
    (eq : am.addr (stage r k) (p + num (2 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 4)
    (hi : a.toNat + 4 ≤ 0x1600000)
    (mask : ∀ j < 4, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root (p + num (2 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    flags (stage r (k + 1)) = flags (stage r k) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? =
        (memStore (r.state k).cpu.external a (lo (stage r k) (gprNumber 0 0 src)))[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p + num (2 + am.tail.length))) 4 := by
    rw [stage_ram]; exact wr
  obtain ⟨hreach, hregs, hflow, hafter, t, hfl, e⟩ := ioStoreEffect o h (p + num (2 + am.tail.length))
    (lo (stage r k) (gprNumber 0 0 src)) wr
    (mov_m32_r32_low_effect_step_data p src am hv hx hb)
    (mov_m32_r32_low_effect_exact_data p src am hv hx hb)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM32R32LowEffect]) hi mask
  exact ⟨hreach, hregs, hfl.trans (e.agrees.agree .flags (by simp [movM32R32LowEffect]) rfl), hflow, hafter⟩

theorem ioStore32Rex (o : Ordinary r) (h : Reached r k root p) (rex : UInt8) (hr : RexNoWPrefix rex.toBitVec) (src : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (part : Slice p (rex :: 0x89 :: am.modrm src :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 4)
    (hi : a.toNat + 4 ≤ 0x1600000)
    (mask : ∀ j < 4, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root (p + num (3 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    flags (stage r (k + 1)) = flags (stage r k) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? =
        (memStore (r.state k).cpu.external a (lo (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)))[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p + num (3 + am.tail.length))) 4 := by
    rw [stage_ram]; exact wr
  obtain ⟨hreach, hregs, hflow, hafter, t, hfl, e⟩ := ioStoreEffect o h (p + num (3 + am.tail.length))
    (lo (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)) wr
    (mov_m32_r32_effect_step_data p rex hr src am hv hx hb)
    (mov_m32_r32_effect_exact_data p rex hr src am hv hx hb)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM32R32Effect]) hi mask
  exact ⟨hreach, hregs, hfl.trans (e.agrees.agree .flags (by simp [movM32R32Effect]) rfl), hflow, hafter⟩

theorem ioStore32ImmRex (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32)
    (part : Slice p (rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)))
    (eq : am.addr (stage r k) (p + num (7 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 4)
    (hi : a.toNat + 4 ≤ 0x1600000)
    (mask : ∀ j < 4, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root (p + num (7 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? = (memStore (r.state k).cpu.external a imm)[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p + num (7 + am.tail.length))) 4 := by
    rw [stage_ram]; exact wr
  obtain ⟨hreach, hregs, hflow, hafter, _⟩ := ioStoreEffect o h (p + num (7 + am.tail.length))
    imm wr
    (mov_m32_imm32_rex_effect_step_data p rex hrex am hv hx hb imm)
    (mov_m32_imm32_rex_effect_exact_data p rex hrex am hv hx hb imm)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM32Imm32Effect]) hi mask
  exact ⟨hreach, hregs, hflow, hafter⟩

private theorem allocofileStoreMask (idx : Fin 128) (off n : Nat) (ho : off + n ≤ 24)
    (j : Nat) (hj : j < n) : OfileBytes idx (ofileAddr idx + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  have hb := ofileAddr_bounds idx
  have h1 := small_add (a := ofileAddr idx) (i := off) (by omega)
  have h2 := small_add (a := ofileAddr idx + BitVec.ofNat 64 off) (i := j) (by omega)
  unfold OfileBytes RangeMask
  omega

private theorem allocpipeStoreMask (p : Fin 16) (off n : Nat) (ho : off + n ≤ 4120)
    (j : Nat) (hj : j < n) : PipeBytes p (pipeAddr p + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  have hb := pipeAddr_bounds p
  have h1 := small_add (a := pipeAddr p) (i := off) (by omega)
  have h2 := small_add (a := pipeAddr p + BitVec.ofNat 64 off) (i := j) (by omega)
  unfold PipeBytes RangeMask
  omega

def FreshPipe (m : Ram) (slot : Fin 16) : Prop :=
  pipeUsed m slot = 1 ∧ memLoad m (pipeAddr slot + 4) 64 = 0x100000001 ∧
    memLoad m (pipeAddr slot + 12) 64 = 0

private theorem loadHalves (m : Ram) (a v : Word) (h : memLoad m a 64 = v) :
    memLoad m a 32 = v.extractLsb' 0 32 ∧ memLoad m (a+4) 32 = v.extractLsb' 32 32 := by
  have lo := Refine.extractLsb'_memLoad m a (n := 64) 0 32 (by decide) (by decide) (by decide)
  have hi := Refine.extractLsb'_memLoad m a (n := 64) 32 32 (by decide) (by decide) (by decide)
  rw [show a + BitVec.ofNat 64 (0 / 8) = a from BitVec.add_zero _,h] at lo
  rw [show a + BitVec.ofNat 64 (32 / 8) = a + 4 from rfl,h] at hi
  exact ⟨lo.symm,hi.symm⟩

theorem pipeCreate_initialize {slot : Fin 16} (o : Ordinary r) (h : Reached r k root 0x20244e)
    (live : LiveTables (r.state k).cpu.external) (off : reg (stage r k) 11 = num (4120*slot.val))
    (rcx : reg (stage r k) 1 = 0x100000001) :
    Reached r (k+4) root 0x20246d ∧ Flow r k (k+4) (PipeBytes slot) ∧
    FreshPipe (r.state (k+4)).cpu.external slot ∧
    ∀ j, j ≠ 3 → reg (stage r (k+4)) j = reg (stage r k) j := by
  have a : Changed r k root 0x202455 3 (reg (stage r k) 11 + 0x212960) :=
    lea64Step o h 0x49 (by decide) 3 (.base 11 (.d32 0x212960)) (by decide) rfl rfl b20244e
  have eq1 : (AddrMode.base 3 .none).addr (stage r (k+1)) 0x20245b = pipeAddr slot := by
    change reg (stage r (k+1)) 3 + 0#64 = _
    rw [BitVec.add_zero,a.val,off]
    exact (pipe_field_addr slot 0 (by decide)).trans (BitVec.add_zero _)
  have bd := pipeAddr_bounds slot
  have b4 : (pipeAddr slot+4).toNat = (pipeAddr slot).toNat + 4 :=
    small_add (a := pipeAddr slot) (i := 4) (by omega)
  have b12 : (pipeAddr slot+12).toNat = (pipeAddr slot).toNat + 12 :=
    small_add (a := pipeAddr slot) (i := 12) (by omega)
  have l1 := live.flow (P := PipeBytes slot) (.plain a.still)
  obtain ⟨r2,g2,f2,m2⟩ := store32ImmStep (P := PipeBytes slot) o a.dest (.base 3 .none)
    (by decide) rfl rfl 1 b202455 eq1 (l1.writable (by omega) (by omega)) (by omega)
    (fun j hj => by simpa only [BitVec.add_zero] using allocpipeStoreMask slot 0 4 (by decide) j hj)
  have eq2 : (AddrMode.base 11 (.d32 0x212964)).addr (stage r (k+2)) 0x202462 = pipeAddr slot+4 := by
    change reg (stage r (k+2)) 11 + 0x212964 = _
    rw [g2 11,a.other 11 (by decide),off]
    exact pipe_field_addr slot 4 (by decide)
  have loc2 : Reached r (k+2) root 0x20245b := r2
  obtain ⟨r3,g3,f3,m3⟩ := Dispatch.store64Step (P := PipeBytes slot) o loc2 0x49 (by decide) 1
    (.base 11 (.d32 0x212964)) (by decide) rfl rfl b20245b eq2
    ((l1.flow f2).writable (by omega) (by omega)) (by omega) (allocpipeStoreMask slot 4 8 (by decide))
  have eq3 : (AddrMode.base 11 (.d32 0x21296c)).addr (stage r (k+3)) 0x20246d = pipeAddr slot+12 := by
    change reg (stage r (k+3)) 11 + 0x21296c = _
    rw [g3 11,g2 11,a.other 11 (by decide),off]
    exact pipe_field_addr slot 12 (by decide)
  have loc3 : Reached r (k+3) root 0x202462 := r3
  obtain ⟨r4,g4,f4,m4⟩ := store64Imm32Step (P := PipeBytes slot) o loc3 0x49 (by decide)
    (.base 11 (.d32 0x21296c)) (by decide) rfl rfl 0 b202462 eq3
    (((l1.flow f2).flow f3).writable (by omega) (by omega)) (by omega) (allocpipeStoreMask slot 12 8 (by decide))
  refine ⟨r4,(Direct.Flow.plain a.still).trans ((f2.trans f3).trans f4),⟨?_,?_,?_⟩,?_⟩
  · unfold pipeUsed
    rw [memLoad_after_store_disjoint 32 m4 (by omega) (by omega) (.inl (by omega)),
        memLoad_after_store_disjoint 32 m3 (by omega) (by omega) (.inl (by omega))]
    exact memLoad_after_store_self m2 (by omega) (by decide) (by decide)
  · rw [memLoad_after_store_disjoint 64 m4 (by omega) (by omega) (.inl (by omega)),
        memLoad_after_store_self m3 (by omega) (by decide) (by decide)]
    change reg (stage r (k+2)) 1 = _
    rw [g2 1,a.other 1 (by decide),rcx]
  · exact memLoad_after_store_self m4 (by omega) (by decide) (by decide)
  · intro j ne; rw [g4 j,g3 j,g2 j,a.other j ne]

private theorem openTable (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0x41,0xbb,0x60,0x1d,0x21,0]) :
    Changed r k root (p+6) 11 0x211d60 := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+6)
    (mov_r32_imm32_rex_effect_step p 0x41 0xbb (by decide) (by unfold MovImmOpcode; decide) 0x211d60)
    (mov_r32_imm32_rex_effect_exact p 0x41 0xbb (by decide) (by unfold MovImmOpcode; decide) 0x211d60)
    h.pc bs rfl rfl
  exact Fetched.change step o e.writes fun j ne => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg 11,.rip]; simp; exact ne) rfl

private theorem testRefs (o : Ordinary r) (h : Reached r k root p) (bs : Slice p [0x45,0x85,0xff]) :
    Retained r k root (p+3) ∧ cc (stage r (k+1)) 4 = (lo (stage r k) 15 == 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (test_r32_r32_rex_effect_step p 0x45 0xff (by decide) rfl)
    (test_r32_r32_rex_effect_exact p 0x45 0xff (by decide) rfl)
    h.pc bs rfl rfl
  have zero : (flags t).ZF = ((lo (stage r k) 15 &&& lo (stage r k) 15) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = _
  rw [cc,condHolds_4,zero,BitVec.and_self]

def openAddr (i : Nat) : Word := num (0x211d60+24*i)

structure FileScan (r : KernelRun) (k l : Nat) (root pc : Word) (i : Nat) : Prop where
  dest : Reached r l root pc
  ptr : reg (stage r l) 11 = openAddr i
  idx : reg (stage r l) 14 = num i
  kept : ∀ j, j ≠ 11 → j ≠ 14 → j ≠ 15 → reg (stage r l) j = reg (stage r k) j
  still : Still r k l

def FirstFile (m : Ram) (idx : Fin 128) : Prop :=
  ofileRefs m idx = 0 ∧ ∀ j : Fin 128, j.val < idx.val → ofileRefs m j ≠ 0

private theorem fileLookRd (o : Ordinary r) (h : Reached r k root 0x202480) (idx : Fin 128)
    (ptr : reg (stage r k) 11 = ofileAddr idx) (live : LiveTables (r.state k).cpu.external) :
    Reached r (k+3) root (if ofileRefs (r.state k).cpu.external idx = 0 then 0x202488 else 0x2024a2) ∧
    reg (stage r (k+3)) 15 = (ofileRefs (r.state k).cpu.external idx).setWidth 64 ∧
    Still r k (k+3) ∧ ∀ j, j ≠ 15 → reg (stage r (k+3)) j = reg (stage r k) j := by
  have bd := ofileAddr_bounds idx
  have eq : (AddrMode.base 11 .none).addr (stage r k) 0x202483 = ofileAddr idx := by
    change reg (stage r k) 11 + 0#64 = _
    rw [BitVec.add_zero,ptr]
  have a : Changed r k root 0x202483 15 ((ofileRefs (r.state k).cpu.external idx).setWidth 64) :=
    ioLoad32 o h 0x45 (by decide) 7 (.base 11 .none) (by decide) rfl rfl b202480 eq
      (live.backed (by omega) (by omega))
  obtain ⟨b,z⟩ := testRefs o a.dest b202483
  have nz : cc (stage r (k+2)) 5 = !(ofileRefs (r.state k).cpu.external idx == 0) := by
    rw [cc,condHolds_5,←condHolds_4,←cc,z,lo,a.val,lo_of_setWidth64]
  have c := cond8 o b.dest 5 0x1a _ nz b202486 (by decide)
  refine ⟨?_,(c.regs 15).trans ((b.regs 15).trans a.val),(a.still.trans b.still).trans c.still,
    fun j ne => by rw [c.regs,b.regs,a.other j ne]⟩
  have dest := c.dest
  by_cases free : ofileRefs (r.state k).cpu.external idx = 0
  · rw [ite_eq_left free]; rw [free,beq_self_eq_true] at dest; exact dest
  · rw [ite_eq_right free]; rw [beq_eq_false_iff_ne.mpr free] at dest; exact dest

private theorem fileSkipRd (o : Ordinary r) (h : Reached r k root 0x20246d)
    (live : LiveTables (r.state k).cpu.external) (i : Nat) (hi : i < 128)
    (used : ∀ j : Fin 128, j.val < i → ofileRefs (r.state k).cpu.external j ≠ 0) :
    FileScan r k (k+3+9*i) root 0x202480 i := by
  induction i with
  | zero =>
    have a := openTable o h b20246d
    have b : Changed r (k+1) root 0x202476 14 0 := xor32SelfRexStep o a.dest 0x45 0xf6 (by decide) rfl rfl b202473
    have c := Dispatch.nop10Step o b.dest b202476
    refine ⟨c.dest,(c.regs 11).trans ((b.other 11 (by decide)).trans a.val),(c.regs 14).trans b.val,
      ?_,(a.still.trans b.still).trans c.still⟩
    intro j j11 j14 _
    rw [c.regs,b.other j j14,a.other j j11]
  | succ i ih =>
    let file : Fin 128 := ⟨i,by omega⟩
    let v := k+3+9*i
    have pre := ih (by omega) (fun j lt => used j (by omega))
    obtain ⟨loc,ref,st,keep⟩ := fileLookRd o pre.dest file pre.ptr
      (live.flow (P := fun _ => False) (.plain pre.still))
    have busy : ofileRefs (r.state v).cpu.external file ≠ 0 := by
      have bd := ofileAddr_bounds file
      unfold ofileRefs; rw [stillMemLoadEq pre.still _ _ (by omega)]
      exact used file (Nat.lt_succ_self _)
    rw [ite_eq_right busy] at loc
    obtain ⟨a,z⟩ := testRefs o loc b2024a2
    rw [lo,ref,lo_of_setWidth64,beq_eq_false_iff_ne.mpr busy] at z
    have b := cond8 o a.dest 4 0x17 false z b2024a5 (by decide)
    have c : Changed r (v+5) root 0x2024aa 14 (reg (stage r (v+5)) 14 + 1) :=
      inc64Step o b.dest 0x49 0xc6 (by decide) rfl rfl b2024a7
    have d : Changed r (v+6) root 0x2024ae 11 (reg (stage r (v+6)) 11 + 24) :=
      add64Imm8Step o c.dest 0x49 0xc3 24 (by decide) rfl rfl b2024aa
    have cnt : reg (stage r (v+7)) 14 = num (i+1) := by
      rw [d.other 14 (by decide),c.val,b.regs,a.regs,keep 14 (by decide),pre.idx,←num_add]; rfl
    obtain ⟨e,flags'⟩ := cmp64Imm32Step o d.dest 0x49 0xfe 128 (by decide) rfl rfl b2024ae
    have nz : cc (stage r (v+8)) 5 = true := by
      rw [cc,flags',condHolds_5,cmpSpec_ZF]
      change (!(reg (stage r (v+7)) 14 == 128)) = true
      have ne : num (i+1) ≠ 128 := by
        intro eq
        have val := congrArg BitVec.toNat eq
        rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at val
        change i+1 = 128 at val; omega
      rw [cnt,beq_eq_false_iff_ne.mpr ne]; rfl
    have f := cond8 o e.dest 5 0xc9 true nz b2024b5 (by decide)
    rw [show k+3+9*(i+1) = v+9 by unfold v; omega]
    refine ⟨f.dest,?_,(f.regs 14).trans ((e.regs 14).trans cnt),?_,
      pre.still.trans (((st.trans a.still).trans b.still).trans
        (((c.still.trans d.still).trans e.still).trans f.still))⟩
    · rw [f.regs,e.regs,d.val,c.other 11 (by decide),b.regs,a.regs,keep 11 (by decide),pre.ptr]
      change num _ + num 24 = num _
      rw [num_add]; congr 1
    · intro j j11 j14 j15
      rw [f.regs,e.regs,d.other j j11,c.other j j14,b.regs,a.regs,keep j j15,pre.kept j j11 j14 j15]

theorem pipeCreate_findRd (o : Ordinary r) (h : Reached r k root 0x20246d)
    (live : LiveTables (r.state k).cpu.external) (file : Fin 128)
    (free : FirstFile (r.state k).cpu.external file) :
    let l := k+3+9*file.val+3
    FileScan r k l root 0x202488 file.val ∧ reg (stage r l) 15 = 0 := by
  have pre := fileSkipRd o h live file.val file.isLt free.2
  obtain ⟨loc,ref,st,keep⟩ := fileLookRd o pre.dest file pre.ptr
    (live.flow (P := fun _ => False) (.plain pre.still))
  have eq : ofileRefs (r.state (k+3+9*file.val)).cpu.external file = 0 := by
    have bd := ofileAddr_bounds file
    unfold ofileRefs; rw [stillMemLoadEq pre.still _ _ (by omega)]; exact free.1
  rw [ite_eq_left eq] at loc
  rw [eq] at ref
  exact ⟨⟨loc,(keep 11 (by decide)).trans pre.ptr,(keep 14 (by decide)).trans pre.idx,
    fun j j11 j14 j15 => (keep j j15).trans (pre.kept j j11 j14 j15),pre.still.trans st⟩,ref⟩

private theorem fileLookWr (o : Ordinary r) (h : Reached r k root 0x2024d0) (idx : Fin 128)
    (ptr : reg (stage r k) 11 = ofileAddr idx) (live : LiveTables (r.state k).cpu.external) :
    Reached r (k+3) root (if ofileRefs (r.state k).cpu.external idx = 0 then 0x2024d8 else 0x2024f2) ∧
    reg (stage r (k+3)) 15 = (ofileRefs (r.state k).cpu.external idx).setWidth 64 ∧
    Still r k (k+3) ∧ ∀ j, j ≠ 15 → reg (stage r (k+3)) j = reg (stage r k) j := by
  have bd := ofileAddr_bounds idx
  have eq : (AddrMode.base 11 .none).addr (stage r k) 0x2024d3 = ofileAddr idx := by
    change reg (stage r k) 11 + 0#64 = _
    rw [BitVec.add_zero,ptr]
  have a : Changed r k root 0x2024d3 15 ((ofileRefs (r.state k).cpu.external idx).setWidth 64) :=
    ioLoad32 o h 0x45 (by decide) 7 (.base 11 .none) (by decide) rfl rfl b2024d0 eq
      (live.backed (by omega) (by omega))
  obtain ⟨b,z⟩ := testRefs o a.dest b2024d3
  have nz : cc (stage r (k+2)) 5 = !(ofileRefs (r.state k).cpu.external idx == 0) := by
    rw [cc,condHolds_5,←condHolds_4,←cc,z,lo,a.val,lo_of_setWidth64]
  have c := cond8 o b.dest 5 0x1a _ nz b2024d6 (by decide)
  refine ⟨?_,(c.regs 15).trans ((b.regs 15).trans a.val),(a.still.trans b.still).trans c.still,
    fun j ne => by rw [c.regs,b.regs,a.other j ne]⟩
  have dest := c.dest
  by_cases free : ofileRefs (r.state k).cpu.external idx = 0
  · rw [ite_eq_left free]; rw [free,beq_self_eq_true] at dest; exact dest
  · rw [ite_eq_right free]; rw [beq_eq_false_iff_ne.mpr free] at dest; exact dest

private theorem fileSkipWr (o : Ordinary r) (h : Reached r k root 0x2024c0)
    (live : LiveTables (r.state k).cpu.external) (i : Nat) (hi : i < 128)
    (used : ∀ j : Fin 128, j.val < i → ofileRefs (r.state k).cpu.external j ≠ 0) :
    FileScan r k (k+3+9*i) root 0x2024d0 i := by
  induction i with
  | zero =>
    have a := openTable o h b2024c0
    have b : Changed r (k+1) root 0x2024c9 14 0 := xor32SelfRexStep o a.dest 0x45 0xf6 (by decide) rfl rfl b2024c6
    have c := Transfer.alignCopy o b.dest b2024c9
    refine ⟨c.dest,(c.regs 11).trans ((b.other 11 (by decide)).trans a.val),(c.regs 14).trans b.val,
      ?_,(a.still.trans b.still).trans c.still⟩
    intro j j11 j14 _
    rw [c.regs,b.other j j14,a.other j j11]
  | succ i ih =>
    let file : Fin 128 := ⟨i,by omega⟩
    let v := k+3+9*i
    have pre := ih (by omega) (fun j lt => used j (by omega))
    obtain ⟨loc,ref,st,keep⟩ := fileLookWr o pre.dest file pre.ptr
      (live.flow (P := fun _ => False) (.plain pre.still))
    have busy : ofileRefs (r.state v).cpu.external file ≠ 0 := by
      have bd := ofileAddr_bounds file
      unfold ofileRefs; rw [stillMemLoadEq pre.still _ _ (by omega)]
      exact used file (Nat.lt_succ_self _)
    rw [ite_eq_right busy] at loc
    obtain ⟨a,z⟩ := testRefs o loc b2024f2
    rw [lo,ref,lo_of_setWidth64,beq_eq_false_iff_ne.mpr busy] at z
    have b := cond32 o a.dest 4 0xffffff28 false z b2024f5 (by decide)
    have c : Changed r (v+5) root 0x2024fe 14 (reg (stage r (v+5)) 14 + 1) :=
      inc64Step o b.dest 0x49 0xc6 (by decide) rfl rfl b2024fb
    have d : Changed r (v+6) root 0x202502 11 (reg (stage r (v+6)) 11 + 24) :=
      add64Imm8Step o c.dest 0x49 0xc3 24 (by decide) rfl rfl b2024fe
    have cnt : reg (stage r (v+7)) 14 = num (i+1) := by
      rw [d.other 14 (by decide),c.val,b.regs,a.regs,keep 14 (by decide),pre.idx,←num_add]; rfl
    obtain ⟨e,flags'⟩ := cmp64Imm32Step o d.dest 0x49 0xfe 128 (by decide) rfl rfl b202502
    have nz : cc (stage r (v+8)) 5 = true := by
      rw [cc,flags',condHolds_5,cmpSpec_ZF]
      change (!(reg (stage r (v+7)) 14 == 128)) = true
      have ne : num (i+1) ≠ 128 := by
        intro eq
        have val := congrArg BitVec.toNat eq
        rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at val
        change i+1 = 128 at val; omega
      rw [cnt,beq_eq_false_iff_ne.mpr ne]; rfl
    have f := cond8 o e.dest 5 0xc5 true nz b202509 (by decide)
    rw [show k+3+9*(i+1) = v+9 by unfold v; omega]
    refine ⟨f.dest,?_,(f.regs 14).trans ((e.regs 14).trans cnt),?_,
      pre.still.trans (((st.trans a.still).trans b.still).trans
        (((c.still.trans d.still).trans e.still).trans f.still))⟩
    · rw [f.regs,e.regs,d.val,c.other 11 (by decide),b.regs,a.regs,keep 11 (by decide),pre.ptr]
      change num _ + num 24 = num _
      rw [num_add]; congr 1
    · intro j j11 j14 j15
      rw [f.regs,e.regs,d.other j j11,c.other j j14,b.regs,a.regs,keep j j15,pre.kept j j11 j14 j15]

theorem pipeCreate_findWr (o : Ordinary r) (h : Reached r k root 0x2024c0)
    (live : LiveTables (r.state k).cpu.external) (file : Fin 128)
    (free : FirstFile (r.state k).cpu.external file) :
    let l := k+3+9*file.val+3
    FileScan r k l root 0x2024d8 file.val ∧ reg (stage r l) 15 = 0 := by
  have pre := fileSkipWr o h live file.val file.isLt free.2
  obtain ⟨loc,ref,st,keep⟩ := fileLookWr o pre.dest file pre.ptr
    (live.flow (P := fun _ => False) (.plain pre.still))
  have eq : ofileRefs (r.state (k+3+9*file.val)).cpu.external file = 0 := by
    have bd := ofileAddr_bounds file
    unfold ofileRefs; rw [stillMemLoadEq pre.still _ _ (by omega)]; exact free.1
  rw [ite_eq_left eq] at loc
  rw [eq] at ref
  exact ⟨⟨loc,(keep 11 (by decide)).trans pre.ptr,(keep 14 (by decide)).trans pre.idx,
    fun j j11 j14 j15 => (keep j j15).trans (pre.kept j j11 j14 j15),pre.still.trans st⟩,ref⟩

def fileHeader (wr : Bool) : Word := if wr then 0x400000001 else 0x300000001

structure FreshFile (m : Ram) (idx : Fin 128) (slot : Fin 16) (wr : Bool) : Prop where
  header : memLoad m (ofileAddr idx) 64 = fileHeader wr
  link : ofileIdx m idx = BitVec.ofNat 32 slot.val
  side : memLoad m (ofileAddr idx+12) 32 = BitVec.ofNat 32 wr.toNat
  offset : memLoad m (ofileAddr idx+16) 64 = 0

theorem freshFile_fields {m : Ram} {idx : Fin 128} {slot : Fin 16} {wr : Bool}
    (f : FreshFile m idx slot wr) :
    ofileRefs m idx = 1 ∧ ofileKind m idx = (if wr then 4 else 3) ∧
    ofileIdx m idx = BitVec.ofNat 32 slot.val := by
  obtain ⟨refs,kind⟩ := loadHalves _ _ _ f.header
  cases wr <;> exact ⟨refs,kind,f.link⟩

private theorem fileStores {idx : Fin 128} {slot : Fin 16} (o : Ordinary r)
    (h : Reached r k root p) (live : LiveTables (r.state k).cpu.external)
    (ptr : reg (stage r k) 11 = ofileAddr idx) (ix : reg (stage r k) 9 = num slot.val)
    (wr : Bool) (rex : UInt8) (hr : RexWPrefix rex.toBitVec) (src : BitVec 3)
    (hx : rexX rex.toBitVec = 0) (hb : rexB rex.toBitVec = 1)
    (data : reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) src) = fileHeader wr)
    (b0 : Slice p [rex,0x89,(AddrMode.base 11 .none).modrm src])
    (b1 : Slice (p+3) [0x45,0x89,0x4b,8])
    (b2 : Slice (p+3+4) (0x41::0xc7::0x43::12::immBytes 32 (BitVec.ofNat 32 wr.toNat)))
    (b3 : Slice (p+3+4+8) [0x49,0xc7,0x43,16,0,0,0,0]) :
    Reached r (k+4) root (p+3+4+8+8) ∧ Flow r k (k+4) (OfileBytes idx) ∧
    FreshFile (r.state (k+4)).cpu.external idx slot wr ∧
    ∀ j, reg (stage r (k+4)) j = reg (stage r k) j := by
  have bd := ofileAddr_bounds idx
  have h8 := ofile8_toNat idx
  have h12 : (ofileAddr idx+12).toNat = (ofileAddr idx).toNat + 12 :=
    small_add (a := ofileAddr idx) (i := 12) (by omega)
  have h16 : (ofileAddr idx+16).toNat = (ofileAddr idx).toNat + 16 :=
    small_add (a := ofileAddr idx) (i := 16) (by omega)
  have e0 : (AddrMode.base 11 .none).addr (stage r k) (p+3) = ofileAddr idx := by
    change reg (stage r k) 11 + 0#64 = _
    rw [BitVec.add_zero,ptr]
  obtain ⟨r1,g1,f1,m1⟩ := Dispatch.store64Step (P := OfileBytes idx) o h rex hr src
    (.base 11 .none) (by decide) hx hb b0 e0 (live.writable (by omega) (by omega)) (by omega)
    (fun j hj => by simpa only [BitVec.add_zero] using allocofileStoreMask idx 0 8 (by decide) j hj)
  have e1 : (AddrMode.base 11 (.d8 8)).addr (stage r (k+1)) (p+3+4) = ofileAddr idx+8 := by
    change reg (stage r (k+1)) 11 + 8 = _; rw [g1 11,ptr]
  have l1 := live.flow f1
  have loc1 : Reached r (k+1) root (p+3) := r1
  obtain ⟨r2,g2,_,f2,m2⟩ := ioStore32Rex (P := OfileBytes idx) o loc1 0x45 (by decide) 1
    (.base 11 (.d8 8)) (by decide) rfl rfl b1 e1 (l1.writable (by omega) (by omega)) (by omega)
    (allocofileStoreMask idx 8 4 (by decide))
  have e2 : (AddrMode.base 11 (.d8 12)).addr (stage r (k+2)) (p+3+4+8) = ofileAddr idx+12 := by
    change reg (stage r (k+2)) 11 + 12 = _; rw [g2 11,g1 11,ptr]
  have l2 := l1.flow f2
  have loc2 : Reached r (k+2) root (p+3+4) := r2
  obtain ⟨r3,g3,f3,m3⟩ := ioStore32ImmRex (P := OfileBytes idx) o loc2 0x41 (by decide)
    (.base 11 (.d8 12)) (by decide) rfl rfl (BitVec.ofNat 32 wr.toNat) b2 e2
    (l2.writable (by omega) (by omega)) (by omega) (allocofileStoreMask idx 12 4 (by decide))
  have e3 : (AddrMode.base 11 (.d8 16)).addr (stage r (k+3)) (p+3+4+8+8) = ofileAddr idx+16 := by
    change reg (stage r (k+3)) 11 + 16 = _; rw [g3 11,g2 11,g1 11,ptr]
  have loc3 : Reached r (k+3) root (p+3+4+8) := r3
  obtain ⟨r4,g4,f4,m4⟩ := store64Imm32Step (P := OfileBytes idx) o loc3 0x49 (by decide)
    (.base 11 (.d8 16)) (by decide) rfl rfl 0 b3 e3
    ((l2.flow f3).writable (by omega) (by omega)) (by omega) (allocofileStoreMask idx 16 8 (by decide))
  refine ⟨r4,(f1.trans f2).trans (f3.trans f4),⟨?_,?_,?_,?_⟩,fun j => by rw [g4 j,g3 j,g2 j,g1 j]⟩
  · rw [memLoad_after_store_disjoint 64 m4 (by omega) (by omega) (.inl (by omega)),
        memLoad_after_store_disjoint 64 m3 (by omega) (by omega) (.inl (by omega)),
        memLoad_after_store_disjoint 64 m2 (by omega) (by omega) (.inl (by omega)),
        memLoad_after_store_self m1 (by omega) (by decide) (by decide),data]
  · unfold ofileIdx
    rw [memLoad_after_store_disjoint 32 m4 (by omega) (by omega) (.inl (by omega)),
        memLoad_after_store_disjoint 32 m3 (by omega) (by omega) (.inl (by omega)),
        memLoad_after_store_self m2 (by omega) (by decide) (by decide)]
    change (reg (stage r (k+1)) 9).setWidth 32 = _
    rw [g1 9,ix]
    apply BitVec.eq_of_toNat_eq
    rw [num,BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [memLoad_after_store_disjoint 32 m4 (by omega) (by omega) (.inl (by omega))]
    exact memLoad_after_store_self m3 (by omega) (by decide) (by decide)
  · exact memLoad_after_store_self m4 (by omega) (by decide) (by decide)

structure StackOut (m : Ram) (a : Word) : Prop where
  low : 0x1200000 ≤ a.toNat
  high : a.toNat + 4 ≤ 0x1600000
  live : ∀ j < 4, (m[a + BitVec.ofNat 64 j]?).isSome

theorem StackOut.move (c : StackOut (r.state k).cpu.external a) (fl : Flow r k l P) :
    StackOut (r.state l).cpu.external a := by
  have hi := c.high
  refine ⟨c.low,hi,fun j hj => fl.live _ (.inl ?_) (c.live j hj)⟩
  rw [small_add (by omega)]; omega

theorem StackOut.writable {m : Ram} (c : StackOut m a) : Writable m a 4 := by
  have hi := c.high
  have lo := c.low
  refine ⟨⟨by omega,Nat.le_trans hi (by decide),c.live⟩,?_⟩
  intro j lt hit
  have bd : 0x1600000 ≤ c6iMetalLayout.pageTables.base.toNat := by decide
  have low := Nat.le_trans bd hit.1
  rw [small_add (by omega)] at low
  omega

theorem StackOut.mask {m : Ram} (c : StackOut m a) (j : Nat) (hj : j < 4) :
    RangeMask a 4 (a+BitVec.ofNat 64 j) := by
  have hi := c.high
  have addr := small_add (a := a) (i := j) (by omega)
  unfold RangeMask
  omega

theorem ioRangeLoad {n : Nat} (fl : Flow r k l P) (bound : a.toNat+n ≤ 0x1600000)
    (off : ∀ x, RangeMask a n x → ¬ P x) (delta bits : Nat) (le : delta+bits/8 ≤ n) :
    memLoad (r.state l).cpu.external (a+BitVec.ofNat 64 delta) bits =
      memLoad (r.state k).cpu.external (a+BitVec.ofNat 64 delta) bits := by
  have hd : (a+BitVec.ofNat 64 delta).toNat = a.toNat + delta := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  refine flowMemLoadEq fl _ _ (by omega) fun j hj => off _ ?_
  have addr := small_add (a := a+BitVec.ofNat 64 delta) (i := j) (by omega)
  unfold RangeMask
  omega

theorem FreshFile.move {idx : Fin 128} {slot : Fin 16} {wr : Bool}
    (f : FreshFile (r.state k).cpu.external idx slot wr) (fl : Flow r k l P)
    (off : ∀ x, OfileBytes idx x → ¬ P x) : FreshFile (r.state l).cpu.external idx slot wr := by
  have bd := ofileAddr_bounds idx
  have eq := ioRangeLoad (a := ofileAddr idx) (n := 24) fl (by omega) off
  have eq0 := eq 0 64 (by decide)
  rw [BitVec.add_zero] at eq0
  exact ⟨eq0.trans f.header,(eq 8 32 (by decide)).trans f.link,(eq 12 32 (by decide)).trans f.side,
    (eq 16 64 (by decide)).trans f.offset⟩

theorem freshPipe_move {slot : Fin 16} (f : FreshPipe (r.state k).cpu.external slot)
    (fl : Flow r k l P) (off : ∀ x, PipeBytes slot x → ¬ P x) :
    FreshPipe (r.state l).cpu.external slot := by
  have bd := pipeAddr_bounds slot
  have eq := ioRangeLoad (a := pipeAddr slot) (n := 4120) fl (by omega) off
  have eq0 := eq 0 32 (by decide)
  rw [BitVec.add_zero] at eq0
  exact ⟨eq0.trans f.1,(eq 4 64 (by decide)).trans f.2.1,(eq 12 64 (by decide)).trans f.2.2⟩

structure FileClaim (r : KernelRun) (k l : Nat) (root pc out : Word) (idx : Fin 128)
    (slot : Fin 16) (wr : Bool) : Prop where
  dest : Reached r l root pc
  flow : Flow r k l (fun x => OfileBytes idx x ∨ RangeMask out 4 x)
  file : FreshFile (r.state l).cpu.external idx slot wr
  result : memLoad (r.state l).cpu.external out 32 = BitVec.ofNat 32 idx.val
  keep : ∀ j, j ≠ 3 → j ≠ 11 → j ≠ 14 → j ≠ 15 → reg (stage r l) j = reg (stage r k) j

theorem pipeCreate_claimRd {idx : Fin 128} {slot : Fin 16} {out : Word}
    (o : Ordinary r) (h : Reached r k root 0x20246d) (live : LiveTables (r.state k).cpu.external)
    (free : FirstFile (r.state k).cpu.external idx)
    (ix : reg (stage r k) 9 = num slot.val) (hdr : reg (stage r k) 2 = fileHeader false)
    (dest : reg (stage r k) 7 = out) (area : StackOut (r.state k).cpu.external out) :
    FileClaim r k (k+3+9*idx.val+3+8) root 0x2024c0 out idx slot false := by
  let t := k+3+9*idx.val+3
  obtain ⟨s,zero⟩ := pipeCreate_findRd o h live idx free
  have prior : Flow r k t (OfileBytes idx) := .plain s.still
  obtain ⟨r4,f4,fresh,keep⟩ := fileStores (idx := idx) (slot := slot) o s.dest (live.flow prior)
    s.ptr ((s.kept 9 (by decide) (by decide) (by decide)).trans ix) false 0x49 (by decide) 2 rfl rfl
    ((s.kept 2 (by decide) (by decide) (by decide)).trans hdr) b202488 b20248b b20248f b202497
  have loc4 : Reached r (t+4) root 0x20249f := r4
  have copy : Changed r (t+4) root 0x2024a2 3 (reg (stage r (t+4)) 14) :=
    mov64RRStep o loc4 0x4c 0xf3 (by decide) rfl b20249f
  obtain ⟨test,flag⟩ := testRefs o copy.dest b2024a2
  rw [lo,copy.other 15 (by decide),keep 15,zero] at flag
  have branch := cond8 o test.dest 4 0x17 true flag b2024a5 (by decide)
  have st := (copy.still.trans test.still).trans branch.still
  have loc7 : Reached r (t+7) root 0x2024be := branch.dest
  have fl : Flow r k (t+7) (OfileBytes idx) := (prior.trans f4).trans (.plain st)
  have regs (j : BitVec 5) (j3 : j ≠ 3) (j11 : j ≠ 11) (j14 : j ≠ 14) (j15 : j ≠ 15) :
      reg (stage r (t+7)) j = reg (stage r k) j := by
    rw [branch.regs,test.regs,copy.other j j3,keep j,s.kept j j11 j14 j15]
  have eq : (AddrMode.base 7 .none).addr (stage r (t+7)) 0x2024c0 = out := by
    change reg (stage r (t+7)) 7 + 0#64 = _
    rw [BitVec.add_zero,regs 7 (by decide) (by decide) (by decide) (by decide),dest]
  obtain ⟨last,g8,_,f8,m8⟩ := ioStore32Low (P := RangeMask out 4) o loc7 3 (.base 7 .none) (by decide)
    rfl rfl b2024be eq (area.move fl).writable area.high area.mask
  refine ⟨last,fl.join f8,?_,?_,fun j j3 j11 j14 j15 => (g8 j).trans (regs j j3 j11 j14 j15)⟩
  · apply fresh.move ((Direct.Flow.plain st).trans f8)
    intro x hit outHit
    have bd := ofileAddr_bounds idx
    have lo := area.low
    unfold OfileBytes RangeMask at hit
    unfold RangeMask at outHit
    omega
  · rw [memLoad_after_store_self m8 area.high (by decide) (by decide)]
    change (reg (stage r (t+7)) 3).setWidth 32 = _
    rw [branch.regs,test.regs,copy.val,keep 14,s.idx]
    apply BitVec.eq_of_toNat_eq
    rw [num,BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega

theorem pipeCreate_claimWr {idx : Fin 128} {slot : Fin 16} {out : Word}
    (o : Ordinary r) (h : Reached r k root 0x2024c0) (live : LiveTables (r.state k).cpu.external)
    (free : FirstFile (r.state k).cpu.external idx)
    (ix : reg (stage r k) 9 = num slot.val) (hdr : reg (stage r k) 8 = fileHeader true)
    (dest : reg (stage r k) 6 = out) (area : StackOut (r.state k).cpu.external out) :
    FileClaim r k (k+3+9*idx.val+3+8) root 0x202425 out idx slot true := by
  let t := k+3+9*idx.val+3
  obtain ⟨s,zero⟩ := pipeCreate_findWr o h live idx free
  have prior : Flow r k t (OfileBytes idx) := .plain s.still
  obtain ⟨r4,f4,fresh,keep⟩ := fileStores (idx := idx) (slot := slot) o s.dest (live.flow prior)
    s.ptr ((s.kept 9 (by decide) (by decide) (by decide)).trans ix) true 0x4d (by decide) 0 rfl rfl
    ((s.kept 8 (by decide) (by decide) (by decide)).trans hdr) b2024d8 b2024db b2024df b2024e7
  have loc4 : Reached r (t+4) root 0x2024ef := r4
  have copy : Changed r (t+4) root 0x2024f2 3 (reg (stage r (t+4)) 14) :=
    mov64RRStep o loc4 0x4c 0xf3 (by decide) rfl b2024ef
  obtain ⟨test,flag⟩ := testRefs o copy.dest b2024f2
  rw [lo,copy.other 15 (by decide),keep 15,zero] at flag
  have branch := cond32 o test.dest 4 0xffffff28 true flag b2024f5 (by decide)
  have st := (copy.still.trans test.still).trans branch.still
  have loc7 : Reached r (t+7) root 0x202423 := branch.dest
  have fl : Flow r k (t+7) (OfileBytes idx) := (prior.trans f4).trans (.plain st)
  have regs (j : BitVec 5) (j3 : j ≠ 3) (j11 : j ≠ 11) (j14 : j ≠ 14) (j15 : j ≠ 15) :
      reg (stage r (t+7)) j = reg (stage r k) j := by
    rw [branch.regs,test.regs,copy.other j j3,keep j,s.kept j j11 j14 j15]
  have eq : (AddrMode.base 6 .none).addr (stage r (t+7)) 0x202425 = out := by
    change reg (stage r (t+7)) 6 + 0#64 = _
    rw [BitVec.add_zero,regs 6 (by decide) (by decide) (by decide) (by decide),dest]
  obtain ⟨last,g8,_,f8,m8⟩ := ioStore32Low (P := RangeMask out 4) o loc7 3 (.base 6 .none) (by decide)
    rfl rfl b202423 eq (area.move fl).writable area.high area.mask
  refine ⟨last,fl.join f8,?_,?_,fun j j3 j11 j14 j15 => (g8 j).trans (regs j j3 j11 j14 j15)⟩
  · apply fresh.move ((Direct.Flow.plain st).trans f8)
    intro x hit outHit
    have bd := ofileAddr_bounds idx
    have lo := area.low
    unfold OfileBytes RangeMask at hit
    unfold RangeMask at outHit
    omega
  · rw [memLoad_after_store_self m8 area.high (by decide) (by decide)]
    change (reg (stage r (t+7)) 3).setWidth 32 = _
    rw [branch.regs,test.regs,copy.val,keep 14,s.idx]
    apply BitVec.eq_of_toNat_eq
    rw [num,BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega

structure FilePair (m : Ram) (rd wr : Fin 128) : Prop where
  first : FirstFile m rd
  lt : rd.val < wr.val
  second : ofileRefs m wr = 0
  earlier : ∀ j : Fin 128, j.val < wr.val → j ≠ rd → ofileRefs m j ≠ 0

theorem flowRefs {idx : Fin 128} (fl : Flow r k l P)
    (off : ∀ x, OfileBytes idx x → ¬ P x) :
    ofileRefs (r.state l).cpu.external idx = ofileRefs (r.state k).cpu.external idx := by
  have bd := ofileAddr_bounds idx
  have eq := ioRangeLoad (a := ofileAddr idx) (n := 24) fl (by omega) off 0 32 (by decide)
  rw [BitVec.add_zero] at eq
  exact eq

theorem FilePair.move {rd wr : Fin 128} (f : FilePair (r.state k).cpu.external rd wr)
    (fl : Flow r k l P) (off : ∀ idx x, OfileBytes idx x → ¬ P x) :
    FilePair (r.state l).cpu.external rd wr := by
  have same (idx : Fin 128) := flowRefs fl (off idx)
  refine ⟨⟨(same rd).trans f.first.1,?_⟩,f.lt,(same wr).trans f.second,?_⟩
  · intro j lt; rw [same]; exact f.first.2 j lt
  · intro j lt ne; rw [same]; exact f.earlier j lt ne

theorem FilePair.next {rd wr : Fin 128} {slot : Fin 16} {out : Word}
    (orig : FilePair (r.state k).cpu.external rd wr)
    (claim : FileClaim r k l root p out rd slot false) (lo : 0x1200000 ≤ out.toNat) :
    FirstFile (r.state l).cpu.external wr := by
  have same (j : Fin 128) (ne : j ≠ rd) :
      ofileRefs (r.state l).cpu.external j = ofileRefs (r.state k).cpu.external j := by
    have bd := ofileAddr_bounds j
    have dis := ofileAddr_disjoint ne
    apply flowRefs claim.flow
    intro x hit bad
    unfold OfileBytes RangeMask at hit
    rcases bad with bad | bad
    · unfold OfileBytes RangeMask at bad; omega
    · unfold RangeMask at bad; omega
  have ne : wr ≠ rd := by have := orig.lt; intro eq; subst wr; omega
  refine ⟨(same wr ne).trans orig.second,?_⟩
  intro j lt
  by_cases eq : j = rd
  · subst j; rw [(freshFile_fields claim.file).1]; decide
  · rw [same j eq]; exact orig.earlier j lt eq

theorem ioWordsRange {vs : List Word} (words : Words (r.state k).cpu.external sp vs)
    (fl : Flow r k l P) (off : ∀ x, RangeMask sp (vs.length*8) x → ¬ P x) :
    Words (r.state l).cpu.external sp vs := by
  induction vs generalizing sp with
  | nil => exact True.intro
  | cons v rest ih =>
    have hi := words.first.hi
    have adv := stepUp words.first.toCell
    simp only [List.length_cons] at off
    refine ⟨flowContains fl words.first ?_,ih words.rest ?_⟩
    · intro j lt
      have addr := small_add (a := sp) (i := j) (by omega)
      exact off _ (by unfold RangeMask; omega)
    · intro x hit
      apply off
      unfold RangeMask at hit ⊢; omega

def CreateWrites (outR outW : Word) (slot : Fin 16) (rd wr : Fin 128) (x : Word) : Prop :=
  PipeBytes slot x ∨ (OfileBytes rd x ∨ RangeMask outR 4 x) ∨ (OfileBytes wr x ∨ RangeMask outW 4 x)

structure Created (r : KernelRun) (k l : Nat) (root outR outW : Word)
    (slot : Fin 16) (rd wr : Fin 128) : Prop where
  dest : Reached r l root 0x202512
  flow : Flow r k l (CreateWrites outR outW slot rd wr)
  value : reg (stage r l) 0 = 0
  pipe : FreshPipe (r.state l).cpu.external slot
  reader : FreshFile (r.state l).cpu.external rd slot false
  writer : FreshFile (r.state l).cpu.external wr slot true
  first : memLoad (r.state l).cpu.external outR 32 = BitVec.ofNat 32 rd.val
  second : memLoad (r.state l).cpu.external outW 32 = BitVec.ofNat 32 wr.val
  kept : ∀ j, j = 4 ∨ j = 12 ∨ j = 13 → reg (stage r l) j = reg (stage r k) j

private theorem pipeFinish (o : Ordinary r) (h : Reached r k root 0x202425)
    (zero : reg (stage r k) 10 = 0) :
    Reached r (k+3) root 0x202512 ∧ Still r k (k+3) ∧ reg (stage r (k+3)) 0 = 0 ∧
      ∀ j, j ≠ 0 → reg (stage r (k+3)) j = reg (stage r k) j := by
  have test : Retained r k root 0x202428 ∧ cc (stage r (k+1)) 4 = true := by
    letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
    obtain ⟨t,step,e⟩ := plain h 0x202428
      (test_r32_r32_rex_effect_step 0x202425 0x45 0xd2 (by decide) rfl)
      (test_r32_r32_rex_effect_exact 0x202425 0x45 0xd2 (by decide) rfl)
      h.pc b202425 rfl rfl
    have z : (flags t).ZF = ((lo (stage r k) 10 &&& lo (stage r k) 10) == 0) := e.flags.2.2.2.1
    refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
    rw [(Fetched.result step o).next o]
    change cc t 4 = true
    rw [cc,condHolds_4,z,lo,zero]; rfl
  have b := cond32 o test.1.dest 4 0xe2 true test.2 b202428 (by decide)
  have c : Changed r (k+2) root 0x202512 0 0 := xor32SelfStep o b.dest 0xc0 rfl rfl b202510
  exact ⟨c.dest,(test.1.still.trans b.still).trans c.still,c.val,
    fun j ne => by rw [c.other j ne,b.regs,test.1.regs]⟩

theorem pipeCreate_commit {rd wr : Fin 128} {slot : Fin 16} {outR outW : Word}
    (o : Ordinary r) (h : Reached r k root 0x20244e)
    (live : LiveTables (r.state k).cpu.external) (pair : FilePair (r.state k).cpu.external rd wr)
    (ix : reg (stage r k) 9 = num slot.val) (zero : reg (stage r k) 10 = 0)
    (off : reg (stage r k) 11 = num (4120*slot.val)) (rcx : reg (stage r k) 1 = 0x100000001)
    (headerR : reg (stage r k) 2 = fileHeader false) (headerW : reg (stage r k) 8 = fileHeader true)
    (rdi : reg (stage r k) 7 = outR) (rsi : reg (stage r k) 6 = outW)
    (rArea : StackOut (r.state k).cpu.external outR) (wArea : StackOut (r.state k).cpu.external outW)
    (apart : outR.toNat + 4 ≤ outW.toNat) :
    ∃ l, Created r k l root outR outW slot rd wr := by
  obtain ⟨beginAt,fp,pipe,kept⟩ := pipeCreate_initialize (slot := slot) o h live off rcx
  have bd := pipeAddr_bounds slot
  have rl := rArea.low
  have wl := wArea.low
  have files := pair.move fp (fun idx x hit bad => by
    have b := ofileAddr_bounds idx
    unfold OfileBytes RangeMask at hit
    unfold PipeBytes RangeMask at bad; omega)
  have reader := pipeCreate_claimRd (slot := slot) o beginAt (live.flow fp) files.first
    ((kept 9 (by decide)).trans ix) ((kept 2 (by decide)).trans headerR)
    ((kept 7 (by decide)).trans rdi) (rArea.move fp)
  have rKeep (j : BitVec 5) (j3 : j ≠ 3) (j11 : j ≠ 11) (j14 : j ≠ 14) (j15 : j ≠ 15) :=
    (reader.keep j j3 j11 j14 j15).trans (kept j j3)
  have writer := pipeCreate_claimWr (slot := slot) o reader.dest ((live.flow fp).flow reader.flow)
    (files.next reader rl)
    ((rKeep 9 (by decide) (by decide) (by decide) (by decide)).trans ix)
    ((rKeep 8 (by decide) (by decide) (by decide) (by decide)).trans headerW)
    ((rKeep 6 (by decide) (by decide) (by decide) (by decide)).trans rsi)
    ((wArea.move fp).move reader.flow)
  have wKeep (j : BitVec 5) (j3 : j ≠ 3) (j11 : j ≠ 11) (j14 : j ≠ 14) (j15 : j ≠ 15) :=
    (writer.keep j j3 j11 j14 j15).trans (rKeep j j3 j11 j14 j15)
  obtain ⟨last,st,answer,regs⟩ := pipeFinish o writer.dest
    ((wKeep 10 (by decide) (by decide) (by decide) (by decide)).trans zero)
  have later := writer.flow.trans (.plain st)
  have afterPipe := reader.flow.join later
  have rb := ofileAddr_bounds rd
  have wb := ofileAddr_bounds wr
  refine ⟨_,last,fp.join afterPipe,answer,?_,?_,?_,?_,?_,?_⟩
  · apply freshPipe_move pipe afterPipe
    intro x hit bad
    unfold PipeBytes RangeMask at hit
    rcases bad with (a|b)|(a|b)
    · unfold OfileBytes RangeMask at a; omega
    · unfold RangeMask at b; omega
    · unfold OfileBytes RangeMask at a; omega
    · unfold RangeMask at b; omega
  · apply reader.file.move later
    intro x hit bad
    have lt := pair.lt
    have sep := ofileAddr_disjoint (i := rd) (j := wr) (by intro e; subst wr; omega)
    unfold OfileBytes RangeMask at hit
    rcases bad with a|b
    · unfold OfileBytes RangeMask at a; omega
    · unfold RangeMask at b; omega
  · exact writer.file.move (Direct.Flow.plain (P := fun _ => False) st) (fun _ _ x => x)
  · have rh := rArea.high
    rw [flowMemLoadEq later _ _ rh,reader.result]
    intro j hj bad
    have addr := small_add (a := outR) (i := j) (by omega)
    rcases bad with a|b
    · unfold OfileBytes RangeMask at a; omega
    · unfold RangeMask at b; omega
  · rw [stillMemLoadEq st _ _ wArea.high,writer.result]
  · intro j ok
    rcases ok with rfl|rfl|rfl
    all_goals exact (regs _ (by decide)).trans (wKeep _ (by decide) (by decide) (by decide) (by decide))

def FirstPipe (m : Ram) (slot : Fin 16) : Prop :=
  pipeUsed m slot = 0 ∧ ∀ j : Fin 16, j.val < slot.val → pipeUsed m j ≠ 0

def CreateMask (sp outR outW : Word) (slot : Fin 16) (rd wr : Fin 128) (x : Word) : Prop :=
  StackPart sp x ∨ CreateWrites outR outW slot rd wr x

structure PipeCreated (r : KernelRun) (k l : Nat) (root ret outR outW : Word)
    (slot : Fin 16) (rd wr : Fin 128) : Prop where
  returned : SyscallResult r k l root ret (reg (stage r k) 4) 0
    (CreateMask (reg (stage r k) 4) outR outW slot rd wr)
  firstPipe : FirstPipe (r.state k).cpu.external slot
  files : FilePair (r.state k).cpu.external rd wr
  pipe : FreshPipe (r.state l).cpu.external slot
  reader : FreshFile (r.state l).cpu.external rd slot false
  writer : FreshFile (r.state l).cpu.external wr slot true
  first : memLoad (r.state l).cpu.external outR 32 = BitVec.ofNat 32 rd.val
  second : memLoad (r.state l).cpu.external outW 32 = BitVec.ofNat 32 wr.val

private theorem createSavedWords {entry : Nat} {slot : Fin 16} {rd wr : Fin 128} {outR outW : Word}
    (w : Words (r.state k).cpu.external (reg (stage r entry) 4 - 32) (createStack r entry ret))
    (flow : Flow r k l (CreateWrites outR outW slot rd wr))
    (stackLow : 0x1200000 ≤ (reg (stage r entry) 4).toNat)
    (above : (reg (stage r entry) 4).toNat + 8 ≤ outR.toNat) (apart : outR.toNat + 4 ≤ outW.toNat) :
    Words (r.state l).cpu.external (reg (stage r entry) 4 - 32) (createStack r entry ret) := by
  apply ioWordsRange w flow
  intro x hit bad
  have t := w.first.lo
  have bd := pipeAddr_bounds slot
  have rb := ofileAddr_bounds rd
  have wb := ofileAddr_bounds wr
  have sp32 : (reg (stage r entry) 4 - 32).toNat = (reg (stage r entry) 4).toNat - 32 := by
    rw [BitVec.toNat_sub,show (32 : Word).toNat = 32 from rfl]; omega
  change (reg (stage r entry) 4 - 32).toNat ≤ x.toNat ∧ x.toNat < (reg (stage r entry) 4 - 32).toNat+40 at hit
  unfold CreateWrites PipeBytes OfileBytes RangeMask at bad
  omega

theorem pipeCreate_success {rd wr : Fin 128} {slot : Fin 16} {outR outW : Word}
    (o : Ordinary r) (a : Entering r k root 0x2023c0 ret 4)
    (live : LiveTables (r.state k).cpu.external)
    (ample : 2 ≤ freeCount (r.state k).cpu.external 128)
    (first : FirstPipe (r.state k).cpu.external slot)
    (pair : FilePair (r.state k).cpu.external rd wr)
    (rdi : reg (stage r k) 7 = outR) (rsi : reg (stage r k) 6 = outW)
    (rArea : StackOut (r.state k).cpu.external outR) (wArea : StackOut (r.state k).cpu.external outW)
    (above : (reg (stage r k) 4).toNat + 8 ≤ outR.toNat) (apart : outR.toNat + 4 ≤ outW.toNat) :
    ∃ l, PipeCreated r k l root ret outR outW slot rd wr := by
  have enter := pipeCreate_enter o a live ample
  obtain ⟨loc,st,ix,zero,off,regs⟩ := pipeCreate_first_free o enter.frame.dest
    (live.flow enter.flow) enter.idx slot (by rw [pipeUsed_stack enter.flow]; exact first.1)
    (fun j lt => by rw [pipeUsed_stack enter.flow]; exact first.2 j lt)
  have start := enter.flow.trans (.plain st)
  have files := pair.move start (fun i x hit bad => by
    have bd := ofileAddr_bounds i
    have := bad.1
    unfold OfileBytes RangeMask at hit; omega)
  obtain ⟨u,done⟩ := pipeCreate_commit (slot := slot) o loc (live.flow start) files ix zero off
    ((regs 1 (by decide) (by decide) (by decide)).trans enter.rcx)
    ((regs 2 (by decide) (by decide) (by decide)).trans enter.rdx)
    ((regs 8 (by decide) (by decide) (by decide)).trans enter.r8)
    ((regs 7 (by decide) (by decide) (by decide)).trans (enter.rdi.trans rdi))
    ((regs 6 (by decide) (by decide) (by decide)).trans (enter.rsi.trans rsi))
    (rArea.move start) (wArea.move start) apart
  have saved := createSavedWords (enter.frame.image.above (.plain st.frame)) done.flow a.stack.words.first.lo above apart
  have frame : CreateFrame r k u root 0x202512 ret :=
    ⟨done.dest,saved,(done.kept 4 (by decide)).trans
      ((regs 4 (by decide) (by decide) (by decide)).trans enter.frame.ptr),
      (done.kept 12 (by decide)).trans ((regs 12 (by decide) (by decide) (by decide)).trans enter.frame.r12),
      (done.kept 13 (by decide)).trans ((regs 13 (by decide) (by decide) (by decide)).trans enter.frame.r13)⟩
  have finish := pipeCreate_unwind o frame a.low
  rw [done.value] at finish
  have tail : Flow r u (u+5) (fun _ => False) := .plain finish.steps
  exact ⟨u+5,ioRebase finish (start.join done.flow),first,pair,
    freshPipe_move done.pipe tail (fun _ _ x => x),done.reader.move tail (fun _ _ x => x),
    done.writer.move tail (fun _ _ x => x),
    (stillMemLoadEq finish.steps _ _ rArea.high).trans done.first,
    (stillMemLoadEq finish.steps _ _ wArea.high).trans done.second⟩

private theorem freeCount_cases (m : Ram) (n : Nat) (bd : n ≤ 128) :
    (freeCount m n = 0 ∧ ∀ j : Fin 128, j.val < n → ofileRefs m j ≠ 0) ∨
    (freeCount m n = 1 ∧ ∃ rd : Fin 128, rd.val < n ∧ FirstFile m rd ∧
      ∀ j : Fin 128, j.val < n → j ≠ rd → ofileRefs m j ≠ 0) ∨
    (∃ rd wr, FilePair m rd wr) := by
  induction n with
  | zero => exact .inl ⟨rfl,fun j lt => by omega⟩
  | succ n ih =>
    let i : Fin 128 := ⟨n,by omega⟩
    have val : i.val = n := rfl
    have bit : freeBit m n = true ↔ ofileRefs m i = 0 := freeBit_iff m i
    rw [freeCount]
    rcases ih (by omega) with ⟨zero,all⟩|⟨one,rd,lt,first,only⟩|pair
    · rw [zero]
      by_cases free : ofileRefs m i = 0
      · rw [bit.mpr free]
        exact .inr (.inl ⟨rfl,i,by omega,⟨free,all⟩,fun j hj ne => all j (by omega)⟩)
      · have no : freeBit m n = false := Bool.eq_false_iff.mpr (fun t => free (bit.mp t))
        rw [no]
        refine .inl ⟨rfl,?_⟩
        intro j hj
        by_cases eq : j = i
        · subst j; exact free
        · exact all j (by omega)
    · rw [one]
      by_cases free : ofileRefs m i = 0
      · exact .inr (.inr ⟨rd,i,first,lt,free,only⟩)
      · have no : freeBit m n = false := Bool.eq_false_iff.mpr (fun t => free (bit.mp t))
        rw [no]
        refine .inr (.inl ⟨rfl,rd,by omega,first,?_⟩)
        intro j hj ne
        by_cases eq : j = i
        · subst j; exact free
        · exact only j (by omega) ne
    · exact .inr (.inr pair)

theorem pipeCreate_has_files {m : Ram} (ample : 2 ≤ freeCount m 128) : ∃ rd wr, FilePair m rd wr := by
  rcases freeCount_cases m 128 (by decide) with ⟨z,_⟩|⟨u,_⟩|pair
  · omega
  · omega
  · exact pair

theorem pipeCreate_has_pipe {m : Ram} (available : ∃ i : Fin 16, pipeUsed m i = 0) :
    ∃ slot, FirstPipe m slot := by
  have aux (n : Nat) (hi : n ≤ 16) :
      (∀ i : Fin 16, i.val < n → pipeUsed m i ≠ 0) ∨ (∃ slot, FirstPipe m slot) := by
    induction n with
    | zero => exact .inl (fun _ lt => by omega)
    | succ n ih =>
      let j : Fin 16 := ⟨n,by omega⟩
      rcases ih (by omega) with all|found
      · by_cases eq : pipeUsed m j = 0
        · exact .inr ⟨j,eq,all⟩
        · refine .inl ?_
          intro i lt
          by_cases same : i = j
          · subst i; exact eq
          · have : j.val = n := rfl
            exact all _ (by omega)
      · exact .inr found
  rcases aux 16 (by decide) with all|found
  · obtain ⟨i,eq⟩ := available
    exact False.elim (all i i.isLt eq)
  · exact found

theorem ioStore16Rex (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (src : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (part : Slice p (0x66 :: rex :: 0x89 :: am.modrm src :: am.tail))
    (eq : am.addr (stage r k) (p + num (4 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 2)
    (hi : a.toNat + 2 ≤ 0x1600000)
    (mask : ∀ j < 2, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root (p + num (4 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? =
        (memStore (r.state k).cpu.external a
          ((reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)).setWidth 16))[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p + num (4 + am.tail.length))) 2 := by
    rw [stage_ram]; exact wr
  obtain ⟨hreach, hregs, hflow, hafter, _⟩ := ioStoreEffect o h (p + num (4 + am.tail.length))
    ((reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)).setWidth 16) wr
    (mov_m16_r16_rex_effect_step_data p rex hrex src am hv hx hb)
    (mov_m16_r16_rex_effect_exact_data p rex hrex src am hv hx hb)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM16R16Effect]) hi mask
  exact ⟨hreach, hregs, hflow, hafter⟩

end JobChannel.HTTPS.Agent.Low
