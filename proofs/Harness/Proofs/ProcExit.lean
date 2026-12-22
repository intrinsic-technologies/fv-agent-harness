import X86Proofs.Instructions.Cmp.Generated.RM.Triple
import X86Proofs.Instructions.Add.Generated.AccImm32.Triple
import Harness.Proofs.TrapOps
import Harness.Proofs.RamfsPut
import Harness.Proofs.UnmapAll

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3200000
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

namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (load32LowStep store32ImmStep cmpMem64Step)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)

variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}

private theorem b200f70 : Slice 0x200f70 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b200f71 : Slice 0x200f71 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b200f74 : Slice 0x200f74 [0x41, 0x57] := by constructor; decide; decide; kernel_rfl
private theorem b200f76 : Slice 0x200f76 [0x41, 0x56] := by constructor; decide; decide; kernel_rfl
private theorem b200f78 : Slice 0x200f78 [0x53] := by constructor; decide; decide; kernel_rfl
private theorem b200f79 : Slice 0x200f79 [0x50] := by constructor; decide; decide; kernel_rfl
private theorem b200f7a : Slice 0x200f7a [0x41, 0x89, 0xf6] := by constructor; decide; decide; kernel_rfl
private theorem b200f7d : Slice 0x200f7d [0x48, 0x89, 0xfb] := by constructor; decide; decide; kernel_rfl
private theorem b200f80 : Slice 0x200f80 [0xb8, 0x10, 0xd2, 0x20, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200f85 : Slice 0x200f85 [0x48, 0x89, 0xf9] := by constructor; decide; decide; kernel_rfl
private theorem b200f88 : Slice 0x200f88 [0x48, 0x29, 0xc1] := by constructor; decide; decide; kernel_rfl
private theorem b200f8b : Slice 0x200f8b [0x48, 0xc1, 0xe9, 0x04] := by constructor; decide; decide; kernel_rfl
private theorem b200f8f : Slice 0x200f8f [0x44, 0x69, 0xf9, 0x09, 0xee, 0x23, 0xb8] := by constructor; decide; decide; kernel_rfl
private theorem b200f96 : Slice 0x200f96 [0xe8, 0x25, 0x13, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200f9b : Slice 0x200f9b [0x8b, 0xbb, 0xd4, 0x02, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200fa1 : Slice 0x200fa1 [0xc7, 0x83, 0xd4, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200fab : Slice 0x200fab [0x48, 0x69, 0xc7, 0x68, 0x20, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200fb2 : Slice 0x200fb2 [0xff, 0x88, 0x00, 0x2b, 0x22, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200fb8 : Slice 0x200fb8 [0xe8, 0x23, 0x23, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200fbd : Slice 0x200fbd [0x48, 0x89, 0xdf] := by constructor; decide; decide; kernel_rfl
private theorem b200fc0 : Slice 0x200fc0 [0xe8, 0x5b, 0x46, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200fc5 : Slice 0x200fc5 [0x44, 0x39, 0x3d, 0x2c, 0xc2, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200fcc : Slice 0x200fcc [0x75, 0x0a] := by constructor; decide; decide; kernel_rfl
private theorem b200fce : Slice 0x200fce [0xc7, 0x05, 0x20, 0xc2, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b200fd8 : Slice 0x200fd8 [0x44, 0x39, 0x3d, 0x11, 0xc2, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200fdf : Slice 0x200fdf [0x75, 0x16] := by constructor; decide; decide; kernel_rfl
private theorem b200fe1 : Slice 0x200fe1 [0x48, 0x8b, 0x3d, 0x28, 0xc0, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200fe8 : Slice 0x200fe8 [0xe8, 0xff, 0x64, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b200fed : Slice 0x200fed [0xc7, 0x05, 0xf9, 0xc1, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b200ff7 : Slice 0x200ff7 [0x48, 0xc7, 0xc0, 0x00, 0xc7, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b200ffe : Slice 0x200ffe [0xeb, 0x08] := by constructor; decide; decide; kernel_rfl
private theorem b201000 : Slice 0x201000 [0x48, 0x05, 0x90, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201006 : Slice 0x201006 [0x74, 0x3e] := by constructor; decide; decide; kernel_rfl
private theorem b201008 : Slice 0x201008 [0x8b, 0x88, 0xc0, 0x0d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20100e : Slice 0x20100e [0x85, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b201010 : Slice 0x201010 [0x74, 0xee] := by constructor; decide; decide; kernel_rfl
private theorem b201012 : Slice 0x201012 [0x8b, 0x90, 0xc8, 0x0d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201018 : Slice 0x201018 [0x3b, 0x93, 0xb4, 0x02, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20101e : Slice 0x20101e [0x75, 0xe0] := by constructor; decide; decide; kernel_rfl
private theorem b201020 : Slice 0x201020 [0xc7, 0x80, 0xc8, 0x0d, 0x21, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20102a : Slice 0x20102a [0x83, 0xf9, 0x03] := by constructor; decide; decide; kernel_rfl
private theorem b20102d : Slice 0x20102d [0x75, 0xd1] := by constructor; decide; decide; kernel_rfl
private theorem b20102f : Slice 0x20102f [0x48, 0xc7, 0x80, 0xc0, 0x0d, 0x21, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20103a : Slice 0x20103a [0xc7, 0x80, 0xc8, 0x0d, 0x21, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201044 : Slice 0x201044 [0xeb, 0xba] := by constructor; decide; decide; kernel_rfl
private theorem b201046 : Slice 0x201046 [0x44, 0x89, 0xb3, 0xd0, 0x02, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20104d : Slice 0x20104d [0x83, 0xbb, 0xb8, 0x02, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201054 : Slice 0x201054 [0x74, 0x0c] := by constructor; decide; decide; kernel_rfl
private theorem b201056 : Slice 0x201056 [0xc7, 0x83, 0xb0, 0x02, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201060 : Slice 0x201060 [0xeb, 0x15] := by constructor; decide; decide; kernel_rfl
private theorem b201062 : Slice 0x201062 [0x48, 0xc7, 0x83, 0xb0, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20106d : Slice 0x20106d [0xc7, 0x83, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b201077 : Slice 0x201077 [0x48, 0x83, 0xc4, 0x08] := by constructor; decide; decide; kernel_rfl
private theorem b20107b : Slice 0x20107b [0x5b] := by constructor; decide; decide; kernel_rfl
private theorem b20107c : Slice 0x20107c [0x41, 0x5e] := by constructor; decide; decide; kernel_rfl
private theorem b20107e : Slice 0x20107e [0x41, 0x5f] := by constructor; decide; decide; kernel_rfl
private theorem b201080 : Slice 0x201080 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b201081 : Slice 0x201081 [0xc3] := by constructor; decide; decide; kernel_rfl

open Sched (R M D Slot proc field fieldNat)
variable {slot s : Slot} {p a : Word} {u : Nat}

theorem cmpRM32 (o : Ordinary r) (h : Reached r k root p)
    (src : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0)
    (part : Slice p (0x3b :: am.modrm src :: am.tail))
    (eq : am.addr (stage r k) (p + num (2 + am.tail.length)) = a)
    (rd : Backed (M r k) a 4) :
    Retained r k root (p + num (2 + am.tail.length)) ∧
    flags (stage r (k+1)) = cmpSpec (lo (stage r k) (gprNumber 0 0 src)) (memLoad (M r k) a 32) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [←eq] at rd ⊢
  have b := rd.busData
  obtain ⟨t, step, e⟩ := plain h (p + num (2 + am.tail.length))
    (cmp_r32_m32_effect_step_data p src am hv hx hb)
    (cmp_r32_m32_effect_exact_data p src am hv hx hb)
    ⟨h.pc,b.limit,b⟩ part rfl rfl
  refine ⟨Fetched.keep step o (fun z => e.agrees.agree (.reg z) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]
  have z : flags t = cmpSpec (lo (stage r k) (gprNumber 0 0 src)) (memLoad (stage r k).external (am.addr (stage r k) (p + num (2 + am.tail.length))) 32) := exactFlags e.flags
  change flags t = _
  rw [z, Backed.load (n := 32) b, stage_ram]

theorem calleeFree {z : BitVec 5} (c : callee z) :
    z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 6 ∧ z ≠ 7 ∧ z ≠ 8 ∧ z ≠ 9 ∧ z ≠ 10 ∧ z ≠ 11 := by
  rw [callee_saved_mem] at c
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem procPlus (s : Slot) {n : Nat} : proc s + num n = field s n := by
  change BitVec.ofNat 64 _ + BitVec.ofNat 64 n = _
  rw [← BitVec.ofNat_add]
  rw [Nat.mul_comm s.val]; rfl

theorem cmpEqual {x y : BitVec 32} (f : flags (stage r k) = cmpSpec x y) :
    cc (stage r k) 4 = decide (x = y) := by
  rw [cc,f,condHolds_4,cmpSpec_ZF]
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem cmpUnequal {x y : BitVec 32} (f : flags (stage r k) = cmpSpec x y) :
    cc (stage r k) 5 = decide (x ≠ y) := by
  rw [cc,f,cmpNe]
  simp only [Ne,BitVec.toNat_inj]

structure SavedField (r : KernelRun) (k : Nat) (root q a : Word) {n : Nat} (v : BitVec n) : Prop where
  dest : Reached r (k+1) root q
  regs : ∀ z, R r (k+1) z = R r k z
  flow : Flow r k (k+1) (RangeMask a (n/8))
  value : D r (k+1) a n = v

theorem put32 (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32)
    (part : Slice p (0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)))
    (eq : am.addr (stage r k) (p + num (6 + am.tail.length)) = a)
    (live : LiveTables (M r k)) (low : 0x20d000 ≤ a.toNat) (high : a.toNat + 4 ≤ 0x222ae0) :
    SavedField r k root (p + num (6 + am.tail.length)) a imm := by
  obtain ⟨d,g,f,v⟩ := store32ImmStep (P := RangeMask a 4) o h am hv hx hb imm part eq
    (live.writable low high) (by omega) (by
      intro i hi; unfold RangeMask; rw [small_add (by omega)]; omega)
  exact ⟨d,g,f,memLoad_after_store_self v (by omega) (by decide) (by decide)⟩

theorem put64 (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32)
    (part : Slice p (0x48 :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)))
    (eq : am.addr (stage r k) (p + num (7 + am.tail.length)) = a)
    (live : LiveTables (M r k)) (low : 0x20d000 ≤ a.toNat) (high : a.toNat + 8 ≤ 0x222ae0) :
    SavedField r k root (p + num (7 + am.tail.length)) a (imm.signExtend 64) := by
  obtain ⟨d,g,f,v⟩ := store64Imm32Step (P := RangeMask a 8) o h 0x48 (by decide) am hv hx.symm hb.symm imm part eq
    (live.writable low high) (by omega) (by
      intro i hi; unfold RangeMask; rw [small_add (by omega)]; omega)
  exact ⟨d,g,f,memLoad_after_store_self v (by omega) (by decide) (by decide)⟩

def reapChildOffset (j : Nat) : Word := 0xffffffffffffc700 + num (912*j)

private theorem childNext (o : Ordinary r) (h : Reached r k root 0x201000)
    (ax : R r k 0 = reapChildOffset s.val) :
    Changed r k root 0x201006 0 (reapChildOffset (s.val+1)) ∧
    cc (stage r (k+1)) 4 = decide (s.val+1 = 16) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x201006
    (add_rax_imm32_effect_step 0x201000 0x48 912 (by decide))
    (add_rax_imm32_effect_exact 0x201000 0x48 912 (by decide)) h.pc b201000 rfl rfl
  have eq : R r k 0 + 912 = reapChildOffset (s.val+1) := by
    rw [ax]; exact (by decide : ∀ i : Slot, reapChildOffset i.val + 912 = reapChildOffset (i.val+1)) s
  constructor
  · rw [←eq]
    exact Fetched.change step o e.writes fun z ne =>
      e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl
  · have ft : flags t = (addSpec (R r k 0) (912 : Word)).2 := exactFlags e.flags
    rw [cc,(Fetched.result step o).next o]
    change condHolds 4 (flags t) = _
    rw [ft]
    change condHolds 4 (addSpec (R r k 0) (912 : Word)).2 = _
    rw [ax]
    exact (by decide : ∀ i : Slot, condHolds 4 (addSpec (reapChildOffset i.val) (912 : Word)).2 =
      decide (i.val+1 = 16)) s

private theorem exitScale (o : Ordinary r) (h : Reached r k root 0x200f8f)
    (cx : R r k 1 = ((proc s - 0x20d210) >>> 4)) :
    Changed r k root 0x200f96 15 (num s.val) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x200f96
    (imul_r32_r32_imm32_rex_effect_step 0x200f8f 0x44 (by decide) 0xf9 rfl 0xb823ee09)
    (imul_r32_r32_imm32_rex_effect_exact 0x200f8f 0x44 (by decide) 0xf9 rfl 0xb823ee09)
    h.pc b200f8f rfl rfl
  have eq : (BitVec.ofInt 32 (((R r k 1).setWidth 32).toInt * (0xb823ee09#32).toInt)).setWidth 64 =
      num s.val := by
    rw [cx]; exact (by decide : ∀ i : Slot, (BitVec.ofInt 32
      ((((proc i - 0x20d210) >>> 4).setWidth 32).toInt * (0xb823ee09#32).toInt)).setWidth 64 =
      num i.val) s
  rw [←eq]
  exact Fetched.change step o e.writes fun z ne =>
    e.agrees.agree (.reg z) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem readLo {z : BitVec 5}
    (h : R r k z = num (ramReadU32 (M r l) a).toNat) :
    lo (stage r k) z = D r l a 32 := by
  rw [num_word_eq_memLoad32] at h
  change (R r k z).setWidth 32 = _
  rw [h]; simp [D]

def Header (s : Slot) := RangeMask (field s 688) 12
def Headers (x : Word) := ∃ s, Header s x

theorem headerMask {off n : Nat} (low : 688 ≤ off) (hi : off+n ≤ 700) (x : Word)
    (h : RangeMask (field s off) n x) : Header s x := by
  have := fieldNat s (j := 688) (by decide)
  have := fieldNat s (j := off) (by omega)
  unfold Header RangeMask; unfold RangeMask at h; omega

def Freed (m : Ram) (s : Slot) :=
  memLoad m (field s 688) 64 = 0 ∧ memLoad m (field s 696) 32 = 0

theorem freedAfter (zero : D r k (field s 688) 64 = 0)
    (fl : Flow r k l (RangeMask (field s 696) 4))
    (pp : D r l (field s 696) 32 = 0) : Freed (M r l) s := by
  have := fieldNat s (j := 688) (by decide)
  have := fieldNat s (j := 696) (by decide)
  refine ⟨(flowMemLoadEq fl _ 64 (by omega) ?_).trans zero,pp⟩
  intro i hi; unfold RangeMask; rw [small_add (by omega)]; omega

def ChildAction (r : KernelRun) (k l : Nat) (s parent : Slot) :=
  let state := D r k (field s 688) 32
  let pp := D r k (field s 696) 32
  let pid := D r k (field parent 692) 32
  (state = 0 ∨ pp ≠ pid) ∧ Still r k l ∨
    state ≠ 0 ∧ pp = pid ∧ D r l (field s 696) 32 = 0 ∧
    ((state = 3 ∧ Freed (M r l) s) ∨
     (state ≠ 3 ∧ Flow r k l (RangeMask (field s 696) 4)))

private theorem childVisit (o : Ordinary r) (h : Reached r k root 0x201008)
    (ax : R r k 0 = reapChildOffset s.val) (bx : R r k 3 = proc slot) (live : LiveTables (M r k)) :
    ∃ l, Reached r l root 0x201000 ∧ (∀ z, z ≠ 1 → z ≠ 2 → R r l z = R r k z) ∧
      Flow r k l (Header s) ∧ ChildAction r k l s slot := by
  have := fieldNat s (j := 688) (by decide)
  have := fieldNat s (j := 696) (by decide)
  have := fieldNat slot (j := 692) (by decide)
  have st : R r k 0 + 0x210dc0 = field s 688 := by
    rw [ax]; exact (by decide : ∀ i : Slot, reapChildOffset i.val + 0x210dc0 = field i 688) s
  have pp : R r k 0 + 0x210dc8 = field s 696 := by
    rw [ax]; exact (by decide : ∀ i : Slot, reapChildOffset i.val + 0x210dc8 = field i 696) s
  have u1 := load32LowStep o h 1 (.base 0 (.d32 0x210dc0)) (by decide) rfl rfl b201008
    (a := field s 688) st (live.backed (by omega) (by omega))
  obtain ⟨u2,f2⟩ := test32SelfStep o u1.dest 0xc9 rfl rfl b20100e
  have cx : lo (stage r (k+1)) 1 = D r k (field s 688) 32 := readLo u1.val
  have t : cc (stage r (k+2)) 4 = decide (D r k (field s 688) 32 = 0) := by
    rw [←cx]; exact f2
  have u3 := cond8 o u2.dest 4 0xee _ t b201010 (by decide)
  have d3 := u3.dest
  have g3 : ∀ z, z ≠ 1 → R r (k+3) z = R r k z := fun z n =>
    (u3.regs z).trans ((u2.regs z).trans (u1.other z n))
  have s3 := (u1.still.trans u2.still).trans u3.still
  by_cases hz : D r k (field s 688) 32 = 0
  · rw [decide_eq_true hz] at d3
    exact ⟨_,d3,fun z n _ => g3 z n,.plain s3,.inl ⟨.inl hz,s3⟩⟩
  rw [decide_eq_false hz] at d3
  have u4 := load32LowStep o d3 2 (.base 0 (.d32 0x210dc8)) (by decide) rfl rfl b201012
    (a := field s 696) (by change R r (k+3) 0 + 0x210dc8 = _; rw [g3 0 (by decide),pp])
    ((live.flow (P := Header s) (.plain s3)).backed (by omega) (by omega))
  have s4 := s3.trans u4.still
  obtain ⟨u5,f5⟩ := cmpRM32 o u4.dest 2 (.base 3 (.d32 692)) (by decide) rfl rfl b201018
    (a := field slot 692) (by
      change reg (stage r (k+4)) 3 + 692 = _
      rw [u4.other 3 (by decide)]; change R r (k+3) 3 + 692 = _; rw [g3 3 (by decide),bx]; exact procPlus slot)
    ((live.flow (P := Header s) (.plain s4)).backed (by omega) (by omega))
  have cond : cc (stage r (k+5)) 5 = decide
      (D r k (field s 696) 32 ≠ D r k (field slot 692) 32) := by
    have dx : lo (stage r (k+4)) 2 = D r k (field s 696) 32 :=
      (readLo u4.val).trans (stillMemLoadEq s3 _ _ (by omega))
    have pid : D r (k+4) (field slot 692) 32 = D r k (field slot 692) 32 :=
      stillMemLoadEq s4 _ _ (by omega)
    rw [←dx,←pid]; exact cmpUnequal f5
  have u6 := cond8 o u5.dest 5 0xe0 _ cond b20101e (by decide)
  have d6 := u6.dest
  have g6 : ∀ z, z ≠ 1 → z ≠ 2 → R r (k+6) z = R r k z := fun z n1 n2 =>
    (u6.regs z).trans ((u5.regs z).trans ((u4.other z n2).trans (g3 z n1)))
  have s6 := (s4.trans u5.still).trans u6.still
  by_cases he : D r k (field s 696) 32 = D r k (field slot 692) 32
  case neg =>
    rw [decide_eq_true he] at d6
    exact ⟨_,d6,g6,.plain s6,.inl ⟨.inr he,s6⟩⟩
  rw [decide_eq_false (Not.intro (fun ne => ne he))] at d6
  have u7 := put32 o d6 (.base 0 (.d32 0x210dc8)) (by decide) rfl rfl 0 b201020
    (a := field s 696) (by change R r (k+6) 0 + 0x210dc8 = _; rw [g6 0 (by decide) (by decide),pp])
    (live.flow (P := Header s) (.plain s6)) (by omega) (by omega)
  obtain ⟨u8,f8⟩ := cmp32Imm8Step o u7.dest 0xf9 3 rfl rfl b20102a
  have cond8' : cc (stage r (k+8)) 5 = decide (D r k (field s 688) 32 ≠ 3) := by
    have cx' : lo (stage r (k+7)) 1 = D r k (field s 688) 32 := by
      change (R r (k+7) 1).setWidth 32 = _
      rw [u7.regs 1]; unfold R; rw [u6.regs 1,u5.regs 1,u4.other 1 (by decide),u3.regs 1,u2.regs 1]
      exact cx
    rw [←cx']; exact cmpUnequal f8
  have u9 := cond8 o u8.dest 5 0xd1 _ cond8' b20102d (by decide)
  have g9 : ∀ z, z ≠ 1 → z ≠ 2 → R r (k+9) z = R r k z := fun z n1 n2 =>
    (u9.regs z).trans ((u8.regs z).trans ((u7.regs z).trans (g6 z n1 n2)))
  have s9 := u8.still.trans u9.still
  have f9 := ((Flow.plain s6).trans u7.flow).trans (.plain s9)
  have fh := f9.allow (headerMask (by decide) (by decide))
  have d9 := u9.dest
  by_cases zombie : D r k (field s 688) 32 = 3
  case neg =>
    rw [decide_eq_true zombie] at d9
    exact ⟨_,d9,g9,fh,.inr ⟨hz,he,(stillMemLoadEq s9 _ _ (by omega)).trans u7.value,
      .inr ⟨zombie,f9⟩⟩⟩
  rw [decide_eq_false (Not.intro (fun ne => ne zombie))] at d9
  have u10 := put64 o d9 (.base 0 (.d32 0x210dc0)) (by decide) rfl rfl 0 b20102f
    (a := field s 688) (by change R r (k+9) 0 + 0x210dc0 = _; rw [g9 0 (by decide) (by decide),st])
    (live.flow fh) (by omega) (by omega)
  have u11 := put32 o u10.dest (.base 0 (.d32 0x210dc8)) (by decide) rfl rfl 0 b20103a
    (a := field s 696) (by
      change R r (k+10) 0 + 0x210dc8 = _; rw [u10.regs,g9 0 (by decide) (by decide),pp])
    ((live.flow fh).flow u10.flow) (by omega) (by omega)
  have u12 := jump8 o u11.dest 0xba b201044 (by decide)
  have g12 : ∀ z, z ≠ 1 → z ≠ 2 → R r (k+12) z = R r k z := fun z n1 n2 =>
    (u12.regs z).trans ((u11.regs z).trans ((u10.regs z).trans (g9 z n1 n2)))
  have f12 := u11.flow.trans (.plain u12.still)
  have endpp : D r (k+12) (field s 696) 32 = 0 := (stillMemLoadEq u12.still _ _ (by omega)).trans u11.value
  exact ⟨_,u12.dest,g12,(fh.trans (u10.flow.allow (headerMask (by decide) (by decide)))).trans
    (f12.allow (headerMask (by decide) (by decide))),.inr ⟨hz,he,endpp,.inl ⟨zombie,
      freedAfter u10.value f12 endpp⟩⟩⟩

inductive ChildVisits (r : KernelRun) (k : Nat) (parent : Slot) : Nat → Nat → Prop
  | nil : ChildVisits r k parent 0 k
  | next {j l m : Nat} (hj : j < 16) (prev : ChildVisits r k parent j l)
      (action : ChildAction r l m ⟨j,hj⟩ parent) (advance : Still r m (m+2)) :
      ChildVisits r k parent (j+1) (m+2)

def PreservesCallee (r : KernelRun) (k l : Nat) := ∀ z, callee z → R r l z = R r k z

theorem PreservesCallee.trans (g : PreservesCallee r k l) (h : PreservesCallee r l u) :
    PreservesCallee r k u := fun z c => (h z c).trans (g z c)

private theorem childrenLoop (o : Ordinary r) (h : Reached r k root 0x201008)
    (ax : R r k 0 = reapChildOffset 0) (bx : R r k 3 = proc slot) (live : LiveTables (M r k))
    (n : Nat) (hn : n ≤ 16) :
    ∃ l, Reached r l root (if n = 16 then 0x201046 else 0x201008) ∧
      R r l 0 = reapChildOffset n ∧ PreservesCallee r k l ∧
      Flow r k l Headers ∧ ChildVisits r k slot n l := by
  induction n with
  | zero => exact ⟨k,h,ax,fun _ _ => rfl,.refl,.nil⟩
  | succ n ih =>
    have lt : n < 16 := by omega
    let s : Slot := ⟨n,lt⟩
    obtain ⟨l,hl,ix,gl,fl,trace⟩ := ih (by omega)
    simp only [show n ≠ 16 by omega, ↓reduceIte] at hl
    obtain ⟨m,hm,gm,fm,action⟩ := childVisit (s := s) o hl ix
      ((gl 3 (by unfold callee; decide)).trans bx) (live.flow fl)
    obtain ⟨a1,zero⟩ := childNext (s := s) o hm ((gm 0 (by decide) (by decide)).trans ix)
    have a2 := cond8 o a1.dest 4 0x3e _ zero b201006 (by decide)
    have st := a1.still.trans a2.still
    refine ⟨m+2,?_,(a2.regs 0).trans a1.val,gl.trans ?_,
      (fl.trans (fm.allow fun _ w => ⟨s,w⟩)).trans (.plain st),.next lt trace action st⟩
    · have d := a2.dest
      by_cases e : n+1 = 16
      · rw [decide_eq_true (show s.val+1 = 16 from e)] at d
        simpa only [e,↓reduceIte] using (show Reached r (m+2) root 0x201046 from d)
      · rw [decide_eq_false (show s.val+1 ≠ 16 from e)] at d
        simpa only [e,↓reduceIte] using (show Reached r (m+2) root 0x201008 from d)
    · intro z c
      obtain ⟨n0,n1,n2,_⟩ := calleeFree c
      exact (a2.regs z).trans ((a1.other z n0).trans (gm z n1 n2))

private theorem children (o : Ordinary r) (h : Reached r k root 0x200ff7)
    (bx : R r k 3 = proc slot) (live : LiveTables (M r k)) :
    ∃ l, Reached r l root 0x201046 ∧ PreservesCallee r k l ∧ Flow r k l Headers ∧
      ChildVisits r (k+2) slot 16 l := by
  have a1 := Trap.mov64Imm32Step o h 0x48 0xc0 (by decide) rfl rfl 0xffffc700 b200ff7
  have a2 := jump8 o a1.dest 8 b200ffe (by decide)
  have st := a1.still.trans a2.still
  obtain ⟨l,d,_,g,f,trace⟩ := childrenLoop o a2.dest ((a2.regs 0).trans a1.val)
    ((a2.regs 3).trans ((a1.other 3 (by decide)).trans bx))
    (live.flow (P := Headers) (.plain st)) 16 (by decide)
  exact ⟨l,d,fun z c => (g z c).trans ((a2.regs z).trans (a1.other z (calleeFree c).1)),
    (Flow.plain st).trans f,trace⟩

private theorem saveStatus (o : Ordinary r) (h : Reached r k root 0x201046)
    (bx : R r k 3 = proc slot) (live : LiveTables (M r k)) :
    SavedField r k root 0x20104d (field slot 720) ((R r k 14).setWidth 32) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  have := fieldNat slot (j := 720) (by decide)
  let am : AddrMode := .base 3 (.d32 720)
  have e : am.addr (stage r k) 0x20104d = field slot 720 := by
    change R r k 3 + 720 = _; rw [bx]; exact procPlus slot
  have wr : Writable (stage r k).external.ram (field slot 720) 4 := by
    rw [stage_ram]; exact live.writable (by omega) (by omega)
  rw [←e] at wr
  obtain ⟨_,step⟩ := store h 0x20104d ((R r k 14).setWidth 32) wr
    (mov_m32_r32_effect_step_data 0x201046 0x44 (by decide) 6 am (by decide) rfl rfl)
    (mov_m32_r32_effect_exact_data 0x201046 0x44 (by decide) 6 am (by decide) rfl rfl)
    ⟨h.pc,wr.valid root⟩ (by unfold am; exact b201046) (Lift.applyWrites_mem_external _ _ _) rfl (fun j => by simp)
  rw [e] at step
  obtain ⟨d,g,f,v⟩ := Dispatch.lowStoreFlow (P := RangeMask (field slot 720) 4) o h.covered step (by omega)
    (by intro i hi; unfold RangeMask; rw [small_add (by omega)]; omega)
  exact ⟨d,g,f,memLoad_after_store_self v (by omega) (by decide) (by decide)⟩

def ExitDisposition (r : KernelRun) (k l : Nat) (slot : Slot) :=
  (D r k (field slot 696) 32 = 0 ∧ Freed (M r l) slot) ∨
  (D r k (field slot 696) 32 ≠ 0 ∧ D r l (field slot 688) 32 = 3 ∧
    Flow r k l (RangeMask (field slot 688) 4))

private theorem dispose (o : Ordinary r) (h : Reached r k root 0x20104d)
    (bx : R r k 3 = proc slot) (live : LiveTables (M r k)) :
    ∃ l, Reached r l root 0x201077 ∧ PreservesCallee r k l ∧ Flow r k l (Header slot) ∧
      ExitDisposition r k l slot := by
  have := fieldNat slot (j := 688) (by decide)
  have := fieldNat slot (j := 696) (by decide)
  obtain ⟨c,f⟩ := cmpMem32LowStep o h (.base 3 (.d32 696)) (by decide) rfl rfl 0 b20104d
    (a := field slot 696) (by change R r k 3 + 696 = _; rw [bx]; exact procPlus slot)
    (live.backed (by omega) (by omega))
  have br := cond8 o c.dest 4 0xc _ (cmpEqual f) b201054 (by decide)
  have st := c.still.trans br.still
  have g : ∀ z, R r (k+2) z = R r k z := fun z => (br.regs z).trans (c.regs z)
  have lv := live.flow (P := Header slot) (.plain st)
  have addr : R r (k+2) 3 + 688 = field slot 688 := by rw [g,bx]; exact procPlus slot
  have d := br.dest
  change Reached r (k+2) root (if decide (D r k (field slot 696) 32 = 0) then
    0x201062 else 0x201056) at d
  by_cases eq : D r k (field slot 696) 32 = 0
  · rw [decide_eq_true eq] at d
    have u := put64 o d (.base 3 (.d32 688)) (by decide) rfl rfl 0 b201062 addr lv
      (by omega) (by omega)
    have v := put32 o u.dest (.base 3 (.d32 696)) (by decide) rfl rfl 0 b20106d
      (a := field slot 696) (by
        change R r (k+3) 3 + 696 = _; rw [u.regs,g,bx]; exact procPlus slot)
      (lv.flow u.flow) (by omega) (by omega)
    exact ⟨_,v.dest,fun z _ => (v.regs z).trans ((u.regs z).trans (g z)),
      ((Flow.plain st).trans (u.flow.allow (headerMask (by decide) (by decide)))).trans
        (v.flow.allow (headerMask (by decide) (by decide))),
      .inl ⟨eq,freedAfter u.value v.flow v.value⟩⟩
  rw [decide_eq_false eq] at d
  have u := put32 o d (.base 3 (.d32 688)) (by decide) rfl rfl 3 b201056 addr lv
    (by omega) (by omega)
  have v := jump8 o u.dest 0x15 b201060 (by decide)
  have fl := ((Flow.plain st).trans u.flow).trans (.plain v.still)
  exact ⟨_,v.dest,fun z _ => (v.regs z).trans ((u.regs z).trans (g z)),
    fl.allow (headerMask (by decide) (by decide)),
    .inr ⟨eq,(stillMemLoadEq v.still _ _ (by omega)).trans u.value,fl⟩⟩

def exitSp (sp : Word) := sp-8-8-8-8-8
def exitWords (r : KernelRun) (k : Nat) (ret : Word) :=
  [R r k 0,R r k 3,R r k 14,R r k 15,R r k 5,ret]

private structure ExitPrologue (r : KernelRun) (k l : Nat) (root sp ret : Word) (slot : Slot) : Prop where
  dest : Reached r l root 0x200f96
  flow : Flow r k l (StackPart sp)
  ptr : R r l 4 = exitSp sp
  saved : Words (M r l) (exitSp sp) (exitWords r k ret)
  bx : R r l 3 = proc slot
  di : R r l 7 = proc slot
  status : (R r l 14).setWidth 32 = (R r k 6).setWidth 32
  ix : R r l 15 = num slot.val
  keep12 : R r l 12 = R r k 12
  keep13 : R r l 13 = R r k 13

private theorem exitEnter (o : Ordinary r) (h : Reached r k root 0x200f70)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Space (M r k) sp 15)
    (di : R r k 7 = proc slot) : ExitPrologue r k (k+13) root sp ret slot := by
  unfold R at ptr
  have stk0 : Stack r k 15 [ret] := Stack.start (by rw [ptr]; exact room) (by rw [ptr]; exact top)
  have le0 : (reg (stage r k) 4).toNat ≤ sp.toNat := Nat.le_of_eq (congrArg BitVec.toNat ptr)
  have p0 := push o h rfl stk0.free.fst 0x55 (by unfold PushOpcode; decide) b200f70
  have stk1 := stk0.push p0
  have le1 : (reg (stage r (k+1)) 4).toNat ≤ sp.toNat := by rw [p0.ptr]; exact sub8_le stk0.free.fst le0
  have p1 := mov64RRStep o p0.dest 0x48 0xe5 (by decide) rfl b200f71
  have stk2 := stk1.still p1.still (p1.other 4 (by decide))
  have le2 : (reg (stage r (k+2)) 4).toNat ≤ sp.toNat := by rw [p1.other 4 (by decide)]; exact le1
  have p2 := pushHi o p1.dest rfl stk2.free.fst 0x57 (by unfold PushOpcode; decide) b200f74
  have stk3 := stk2.push p2
  have le3 : (reg (stage r (k+3)) 4).toNat ≤ sp.toNat := by rw [p2.ptr]; exact sub8_le stk2.free.fst le2
  have p3 := pushHi o p2.dest rfl stk3.free.fst 0x56 (by unfold PushOpcode; decide) b200f76
  have stk4 := stk3.push p3
  have le4 : (reg (stage r (k+4)) 4).toNat ≤ sp.toNat := by rw [p3.ptr]; exact sub8_le stk3.free.fst le3
  have p4 := push o p3.dest rfl stk4.free.fst 0x53 (by unfold PushOpcode; decide) b200f78
  have stk5 := stk4.push p4
  have le5 : (reg (stage r (k+5)) 4).toNat ≤ sp.toNat := by rw [p4.ptr]; exact sub8_le stk4.free.fst le4
  have p5 := push o p4.dest rfl stk5.free.fst 0x50 (by unfold PushOpcode; decide) b200f79
  have stk6 := stk5.push p5
  have fl : Flow r k (k+6) (StackPart sp) := ((((((pushFlow p0 le0).trans (.plain p1.still)).trans (pushFlow p2 le2)).trans (pushFlow p3 le3)).trans (pushFlow p4 le4)).trans (pushFlow p5 le5))
  have pos : reg (stage r (k+6)) 4 = sp-8-8-8-8-8 := by rw [p5.ptr, p4.ptr, p3.ptr, p2.ptr, p1.other 4 (by decide), p0.ptr,ptr]
  have sv15 : reg (stage r (k+2)) 15 = reg (stage r k) 15 := by rw [p1.other 15 (by decide), p0.regs 15 (by decide)]
  have sv14 : reg (stage r (k+3)) 14 = reg (stage r k) 14 := by rw [p2.regs 14 (by decide), p1.other 14 (by decide), p0.regs 14 (by decide)]
  have sv3 : reg (stage r (k+4)) 3 = reg (stage r k) 3 := by rw [p3.regs 3 (by decide), p2.regs 3 (by decide), p1.other 3 (by decide), p0.regs 3 (by decide)]
  have sv0 : reg (stage r (k+5)) 0 = reg (stage r k) 0 := by rw [p4.regs 0 (by decide), p3.regs 0 (by decide), p2.regs 0 (by decide), p1.other 0 (by decide), p0.regs 0 (by decide)]
  have saved := stk6.words
  rw [pos] at saved
  change Words (M r (k+6)) (sp-8-8-8-8-8) [reg (stage r (k+5)) 0,reg (stage r (k+4)) 3,reg (stage r (k+3)) 14,reg (stage r (k+2)) 15,reg (stage r k) 5,ret] at saved
  rw [sv0,sv3,sv14,sv15] at saved
  have arg6 : reg (stage r (k+6)) 6 = reg (stage r k) 6 := by rw [p5.regs 6 (by decide), p4.regs 6 (by decide), p3.regs 6 (by decide), p2.regs 6 (by decide), p1.other 6 (by decide), p0.regs 6 (by decide)]
  have arg7 : reg (stage r (k+6)) 7 = reg (stage r k) 7 := by rw [p5.regs 7 (by decide), p4.regs 7 (by decide), p3.regs 7 (by decide), p2.regs 7 (by decide), p1.other 7 (by decide), p0.regs 7 (by decide)]
  have arg12 : reg (stage r (k+6)) 12 = reg (stage r k) 12 := by rw [p5.regs 12 (by decide), p4.regs 12 (by decide), p3.regs 12 (by decide), p2.regs 12 (by decide), p1.other 12 (by decide), p0.regs 12 (by decide)]
  have arg13 : reg (stage r (k+6)) 13 = reg (stage r k) 13 := by rw [p5.regs 13 (by decide), p4.regs 13 (by decide), p3.regs 13 (by decide), p2.regs 13 (by decide), p1.other 13 (by decide), p0.regs 13 (by decide)]
  have u1 := mov32RRRexStep o p5.dest 0x41 0xf6 (by decide) rfl b200f7a
  have u2 := mov64RRStep o u1.dest 0x48 0xfb (by decide) rfl b200f7d
  have u3 := mov32Imm32Step o u2.dest 0xb8 (by unfold MovImmOpcode; decide) 0x20d210 b200f80
  have u4 := mov64RRStep o u3.dest 0x48 0xf9 (by decide) rfl b200f85
  have u5 := subProcBase o u4.dest b200f88
  obtain ⟨u6,_⟩ := Trap.shr64Imm8Step o u5.dest 0x48 0xe9 4 (by decide) rfl rfl b200f8b
  unfold R at di
  have src : reg (stage r (k+7)) 7 = proc slot := (u1.other 7 (by decide)).trans (arg7.trans di)
  have cx : R r (k+12) 1 = ((proc slot - 0x20d210) >>> 4) := by
    have v : reg (stage r (k+11)) 1 = reg (stage r (k+10)) 1 - reg (stage r (k+10)) 0 := u5.val
    change reg (stage r (k+12)) 1 = _
    erw [u6.val]; change reg (stage r (k+11)) 1 >>> 4 = _
    rw [v,u4.other 0 (by decide)]
    erw [u4.val,u3.val]; change (reg (stage r (k+9)) 7 - 0x20d210) >>> 4 = _
    rw [u3.other 7 (by decide),u2.other 7 (by decide),src]
  have u7 := exitScale o u6.dest cx
  have st := ((((((u1.still.trans u2.still).trans u3.still).trans u4.still).trans u5.still).trans u6.still).trans u7.still)
  refine ⟨u7.dest,fl.trans (.plain st),?_,saved.above (.plain st.frame),?_,?_,?_,u7.val,?_,?_⟩
  · unfold R; rw [u7.other 4 (by decide), u6.other 4 (by decide), u5.other 4 (by decide), u4.other 4 (by decide), u3.other 4 (by decide), u2.other 4 (by decide), u1.other 4 (by decide),pos]; rfl
  · unfold R; rw [u7.other 3 (by decide), u6.other 3 (by decide), u5.other 3 (by decide), u4.other 3 (by decide), u3.other 3 (by decide)]; exact u2.val.trans src
  · unfold R; rw [u7.other 7 (by decide), u6.other 7 (by decide), u5.other 7 (by decide), u4.other 7 (by decide), u3.other 7 (by decide), u2.other 7 (by decide),src]
  · unfold R; rw [u7.other 14 (by decide), u6.other 14 (by decide), u5.other 14 (by decide), u4.other 14 (by decide), u3.other 14 (by decide), u2.other 14 (by decide)]
    have v : reg (stage r (k+7)) 14 = ((reg (stage r (k+6)) 6).setWidth 32).setWidth 64 := u1.val
    rw [v,arg6]; simp
  · unfold R; rw [u7.other 12 (by decide), u6.other 12 (by decide), u5.other 12 (by decide), u4.other 12 (by decide), u3.other 12 (by decide), u2.other 12 (by decide), u1.other 12 (by decide),arg12]
  · unfold R; rw [u7.other 13 (by decide), u6.other 13 (by decide), u5.other 13 (by decide), u4.other 13 (by decide), u3.other 13 (by decide), u2.other 13 (by decide), u1.other 13 (by decide),arg13]

theorem pipeAfterStack (fl : Flow r k l (StackPart sp))
    (hv : PipeIdxValid (r.state k).cpu.external) : PipeIdxValid (r.state l).cpu.external := by
  intro idx hr hk
  have hb := ofileAddr_bounds idx
  have off : ∀ off0 : Nat, off0 + 4 ≤ 24 →
      memLoad (r.state l).cpu.external (ofileAddr idx + BitVec.ofNat 64 off0) 32 =
      memLoad (r.state k).cpu.external (ofileAddr idx + BitVec.ofNat 64 off0) 32 := fun off0 ho =>
    flowMemLoadEq fl (ofileAddr idx + BitVec.ofNat 64 off0) 32
      (by rw [small_add (by omega)]; omega) (fun b hb' h => by
        have h1 := small_add (a := ofileAddr idx) (i := off0) (by omega)
        have h2 := small_add (a := ofileAddr idx + BitVec.ofNat 64 off0) (i := b) (by omega)
        have := h.1; omega
        )
  have hrEq : ofileRefs (r.state l).cpu.external idx = ofileRefs (r.state k).cpu.external idx := by
    have := off 0 (by decide); rwa [BitVec.add_zero] at this
  have hkEq : ofileKind (r.state l).cpu.external idx = ofileKind (r.state k).cpu.external idx := off 4 (by decide)
  have hiEq : ofileIdx (r.state l).cpu.external idx = ofileIdx (r.state k).cpu.external idx := off 8 (by decide)
  rw [hiEq]; exact hv idx (hrEq ▸ hr) (hkEq ▸ hk)

structure ExitReady (r : KernelRun) (k : Nat) (root : Word) (slot : Slot) : Prop where
  live : LiveTables (M r k)
  bank : UnmapBank r k slot
  rt : Sched.IsRoot root
  boot : D r k 0x20d010 64 = c6iMetalLayout.kernelPml4
  entry : D r k (slotEntry slot) 64 = c6iMetalLayout.slotPml4 slot
  cr3 : D r k (UserRoot slot) 64 = c6iMetalLayout.slotPml4 slot
  valid : FdValidTable (M r k) slot
  pipes : PipeIdxValid (M r k)
  links : ValidRamfsLinks r root
  cwd : ∀ j, Reached r j root 0x200fab → R r j 3 = proc slot →
    RamLive (M r j) ∧ ∃ i : Fin 256, R r j 7 = num i.val ∧ BlockBounds (M r j) i

theorem stackRead (f : Flow r k l (StackPart sp)) (a : Word) (n : Nat)
    (hi : a.toNat + n/8 ≤ 0x1200000) : D r l a n = D r k a n :=
  flowMemLoadEq f a n (by omega) (fun i h => by
    unfold StackPart; rw [small_add (by omega)]; omega)

theorem ExitReady.stack (e : ExitReady r k root slot) (f : Flow r k l (StackPart sp))
    (hi : sp.toNat + 8 ≤ 0x1600000) : ExitReady r l root slot := by
  have := slotEntryNat slot
  have cr : (UserRoot slot).toNat = 0x20d210 + 912*slot.val + 728 := fieldNat slot (by decide)
  exact ⟨e.live.flow f,e.bank.flow f (fun x w => unmapOffSpine hi x (.inl w)),e.rt,
    (stackRead f _ _ (by decide)).trans e.boot,(stackRead f _ _ (by omega)).trans e.entry,
    (stackRead f _ _ (by omega)).trans e.cr3,fun j => by
      rw [(fdReadPreserved_stack f slot j).1]; exact e.valid j,
    pipeAfterStack f e.pipes,e.links,e.cwd⟩

def ClosedFds (m m' : Ram) (slot : Slot) :=
  (∀ j, fdOfile m' slot j = 0 ∧ fdFlags m' slot j = 0) ∧
  ∀ s, s ≠ slot → ∀ j, fdOfile m' s j = fdOfile m s j ∧ fdFlags m' s j = fdFlags m s j

private theorem closeFds (o : Ordinary r) (h : Reached r k root 0x200f96)
    (ptr : R r k 4 = sp) (room : Space (M r k) sp 10)
    (di : R r k 7 = proc slot) (e : ExitReady r k root slot) :
    ∃ l, Reached r l root 0x200f9b ∧ PreservesCallee r k l ∧
      Flow r k l (FdLifecycleMask sp slot) ∧ ClosedFds (M r k) (M r l) slot := by
  have c := call o h (by unfold R at ptr; rw [ptr]) room.fst 0x1325 b200f96 (by decide)
  have f : Flow r k (k+1) (StackPart sp) := Flow.push c (sub8Bound room.fst)
  have valid : FdValidTable (M r (k+1)) slot := fun j => by
    rw [(fdReadPreserved_stack f slot j).1]; exact e.valid j
  obtain ⟨l,z,zero,other,_⟩ := fd_close_all_verified (depth := 5) (by decide) o c.dest c.ptr
    ⟨c.keep room.fst,c.top⟩ (flowSpace f room.rest) (by decide) (e.live.flow f)
    ((c.regs 7 (by decide)).trans di) valid (pipeAfterStack f e.pipes) e.links
  refine ⟨l,z.dest,?_,(f.allow fun _ => Or.inl).trans (z.flow.allow ?_),zero,?_⟩
  · intro j hj
    by_cases eq : j = 4
    · subst j; exact z.rsp.trans ((BitVec.sub_add_cancel sp 8).trans ptr.symm)
    exact (z.callee j hj eq).trans (c.regs j eq)
  · intro x w
    exact w.elim (fun t => .inl ⟨t.1,Nat.lt_of_lt_of_le t.2
      (sub8_le room.fst (Nat.le_refl _))⟩) Or.inr
  · intro s ne j
    have v := other s ne j
    have u := fdReadPreserved_stack f s j
    exact ⟨v.1.trans u.1,v.2.trans u.2⟩

def CwdWrites (sp : Word) (slot : Slot) (x : Word) :=
  StackPart sp x ∨ RamfsBytes x ∨ RangeMask (field slot 724) 4 x

def CwdDropped (r : KernelRun) (k l : Nat) (root sp : Word) (slot : Slot) :=
  D r l (field slot 724) 32 = 0 ∧
  ∃ i : Fin 256, D r k (field slot 724) 32 = BitVec.ofNat 32 i.val ∧
    D r (k+2) (field slot 724) 32 = 0 ∧
    D r (k+5) (inoField i 32) 32 = D r (k+2) (inoField i 32) 32 - 1 ∧
    InodePutResult r (k+5) l root 0x200fbd (sp-8) i

private theorem dropCwd {j : Nat} (o : Ordinary r) (h : Reached r k root 0x200f9b)
    (ptr : R r k 4 = sp) (room : Space (M r k) sp 2)
    (bx : R r k 3 = proc slot) (live : LiveTables (M r k)) (e : ExitReady r j root slot) :
    ∃ l, Reached r l root 0x200fbd ∧ PreservesCallee r k l ∧
      Flow r k l (CwdWrites sp slot) ∧ CwdDropped r k l root sp slot := by
  have := fieldNat slot (j := 724) (by decide)
  have v := load32LowStep o h 7 (.base 3 (.d32 724)) (by decide) rfl rfl b200f9b
    (a := field slot 724) (by change R r k 3 + 724 = _; rw [bx]; exact procPlus slot)
    (live.backed (by omega) (by omega))
  have bx' := (v.other 3 (by decide)).trans bx
  have w := put32 o v.dest (.base 3 (.d32 724)) (by decide) rfl rfl 0 b200fa1
    (a := field slot 724) (by change reg (stage r (k+1)) 3 + 724 = _; rw [bx']; exact procPlus slot)
    (live.flow (P := CwdWrites sp slot) (.plain v.still)) (by omega) (by omega)
  have f := (Flow.plain v.still).trans w.flow
  have g : PreservesCallee r k (k+2) := fun z c =>
    (w.regs z).trans (v.other z (calleeFree c).2.2.2.2.1)
  obtain ⟨rl,i,di,bb⟩ := e.cwd _ w.dest ((w.regs 3).trans bx')
  have val : D r k (field slot 724) 32 = BitVec.ofNat 32 i.val := by
    have id : R r (k+1) 7 = num i.val := (w.regs 7).symm.trans di
    rw [←readLo (show R r (k+1) 7 = _ from v.val)]
    change (R r (k+1) 7).setWidth 32 = _
    rw [id]
    exact (congrArg (BitVec.setWidth 32) (ofNat32_setWidth64 (n := i.val) (by omega)).symm).trans
      (lo_of_setWidth64 _)
  obtain ⟨l,d,keep,fl,refs,put⟩ := dropInode o w.dest ((g 4 (by unfold callee; decide)).trans ptr)
    (flowSpace f room) di rl bb 0x2323 b200fab b200fb2 b200fb8 (by decide) (by decide)
  exact ⟨l,d,g.trans keep,(f.allow fun _ y => .inr (.inr y)).trans
    (fl.allow fun _ y => y.elim Or.inl (fun a => .inr (.inl (inodeWrites_ramfs a)))),
    (flowMemLoadEq fl _ _ (by omega) (by
      intro j hj; apply putWrites_offTables; rw [small_add (by omega)]; omega)).trans w.value,
    i,val,w.value,refs,put⟩

def Cleanup (sp : Word) (slot : Slot) (x : Word) :=
  FdLifecycleMask sp slot x ∨ CwdWrites sp slot x

theorem cleanupBounds {x : Word} (w : Cleanup sp slot x) :
    StackPart sp x ∨ (0x211d60 ≤ x.toNat ∧ x.toNat < 0x629980) ∨
    (0x20d210 + 912*slot.val + 724 ≤ x.toNat ∧ x.toNat < 0x20d210 + 912*slot.val + 728) ∨
    (0x20d210 + 912*slot.val + 776 ≤ x.toNat ∧ x.toNat < 0x20d210 + 912*slot.val + 904) := by
  have := fieldNat slot (j := 724) (by decide)
  rcases w with (v|v|v|v|v)|(v|v|v)
  · exact .inl v
  · have := procFdBytes_bounds slot v; omega
  · unfold AllOfileBytes at v; omega
  · unfold AllPipeBytes at v; omega
  · unfold RamfsBytes at v; omega
  · exact .inl v
  · unfold RamfsBytes at v; omega
  · unfold RangeMask at v; omega

theorem cleanupBoot (f : Flow r k l (Cleanup sp slot)) (a : Word) (n : Nat)
    (hi : a.toNat + n/8 ≤ 0x20d210) : D r l a n = D r k a n := by
  refine flowMemLoadEq f _ _ (by omega) ?_
  intro i h w
  have b := cleanupBounds w
  unfold StackPart at b; rw [small_add (by omega)] at b; omega

private theorem unmapCall {j : Nat} (o : Ordinary r) (hw : Sched.Hardware r)
    (h : Reached r k root 0x200fbd) (ptr : R r k 4 = sp) (room : Space (M r k) sp 2)
    (bx : R r k 3 = proc slot) (hi : sp.toNat + 8 ≤ 0x1600000)
    (pre : Flow r j k (Cleanup sp slot)) (e : ExitReady r j root slot) :
    ∃ l, Unmapped r (k+2) l root 0x200fc5 (sp-8) slot ∧ PreservesCallee r k l ∧
      ProcFlow r k l (UnmapWrites sp slot) ∧
      unmapRoot (M r (k+2)) root slot = unmapRoot (M r j) root slot := by
  have v := mov64RRStep o h 0x48 0xdf (by decide) rfl b200fbd
  have pos : reg (stage r (k+1)) 4 = sp := (v.other 4 (by decide)).trans ptr
  have space := flowSpace (P := StackPart sp) (.plain v.still) room
  have c := call o v.dest (by rw [pos]) space.fst 0x465b b200fc0 (by decide)
  have f : Flow r k (k+2) (StackPart sp) :=
    (Flow.plain v.still).trans (Flow.push c (sub8Bound space.fst))
  have fl := pre.trans (f.allow fun _ w => .inl (.inl w))
  have bank := e.bank.flow fl (by
    intro x w spine
    have b := cleanupBounds w
    have := Nat.le_trans (show 0x1a00000 ≤ c6iMetalLayout.pageTables.base.toNat by decide) spine.1.1
    unfold StackPart at b; omega)
  have cr : (UserRoot slot).toNat = 0x20d210 + 912*slot.val + 728 := fieldNat slot (by decide)
  have cr3 : D r (k+2) (UserRoot slot) 64 = c6iMetalLayout.slotPml4 slot := by
    refine (flowMemLoadEq fl _ _ (by omega) ?_).trans e.cr3
    intro i lt w
    have b := cleanupBounds w
    unfold StackPart at b; rw [small_add (by omega)] at b; omega
  have := slotEntryNat slot
  obtain ⟨l,un⟩ := user_unmap_all o hw c.dest c.ptr ⟨c.keep space.fst,c.top⟩
    (flowSpace (Flow.push c (sub8Bound space.fst)) space.rest) (by decide)
    ((c.regs 7 (by decide)).trans (v.val.trans bx)) bank e.rt (e.live.flow fl)
    ((cleanupBoot fl _ _ (by omega)).trans e.entry) cr3
  refine ⟨l,un,?_,(ProcFlow.ofFlow (f.allow fun _ => Or.inl)).trans (un.back.flow.allow ?_),?_⟩
  · intro z hz
    by_cases eq : z = 4
    · subst z; exact un.back.rsp.trans ((BitVec.sub_add_cancel sp 8).trans ptr.symm)
    exact (un.back.callee z hz eq).trans ((c.regs z eq).trans (v.other z (calleeFree hz).2.2.2.2.1))
  · intro x w
    exact w.elim (fun t => .inl ⟨t.1,Nat.lt_of_lt_of_le t.2
      (sub8_le space.fst (Nat.le_refl _))⟩) Or.inr
  · unfold unmapRoot; have cur := cleanupBoot fl 0x20d1f0 32 (by decide)
    unfold D at cur; rw [cur]

theorem ownerTest {q : Word} (o : Ordinary r) (h : Reached r k root p)
    (ix : R r k 15 = num slot.val) (disp : BitVec 32)
    (part : Slice p (0x44 :: 0x39 :: (AddrMode.rip disp).modrm 7 :: (AddrMode.rip disp).tail))
    (eq : (AddrMode.rip disp).addr (stage r k) (p+7) = a)
    (live : LiveTables (M r k)) (low : 0x20d000 ≤ a.toNat) (high : a.toNat + 4 ≤ 0x222ae0)
    (rel : BitVec 8) (branch : Slice (p+7) (jccOpcode8 5 :: immBytes 8 rel))
    (target : branchTarget (p+7) 2 (rel.signExtend 64) = q) (qlo : q.toNat < 2^32) :
    Reached r (k+2) root (if D r k a 32 = BitVec.ofNat 32 slot.val then p+9 else q) ∧
    Still r k (k+2) ∧ (∀ z, R r (k+2) z = R r k z) := by
  obtain ⟨v,f⟩ := cmpMR32Rex o h 0x44 (by decide) 7 (.rip disp) True.intro rfl rfl part eq
    (live.backed low high)
  have cond : cc (stage r (k+1)) 5 = decide (D r k a 32 ≠ BitVec.ofNat 32 slot.val) := by
    have e : lo (stage r k) 15 = BitVec.ofNat 32 slot.val := by
      change (R r k 15).setWidth 32 = _; rw [ix]; exact Sched.keyLow slot
    rw [←e]; exact cmpUnequal f
  change Retained r k root (p+7) at v
  have br := cond8 o v.dest 5 rel _ cond branch (by rw [target]; exact qlo)
  refine ⟨?_,v.still.trans br.still,fun z => (br.regs z).trans (v.regs z)⟩
  have d := br.dest
  rw [target,show p+7+2 = p+9 by rw [BitVec.add_assoc]; rfl] at d
  by_cases e : D r k a 32 = BitVec.ofNat 32 slot.val <;> simpa [e] using d

def dropOwner (v : BitVec 32) (slot : Slot) :=
  if v = BitVec.ofNat 32 slot.val then (0xffffffff : BitVec 32) else v

private theorem fpuDrop (o : Ordinary r) (h : Reached r k root 0x200fc5)
    (ix : R r k 15 = num slot.val) (live : LiveTables (M r k)) :
    ∃ l, Reached r l root 0x200fd8 ∧ PreservesCallee r k l ∧
      Flow r k l (RangeMask 0x20d1f8 4) ∧
      D r l 0x20d1f8 32 = dropOwner (D r k 0x20d1f8 32) slot := by
  obtain ⟨d,st,g⟩ := ownerTest (a := 0x20d1f8) (q := 0x200fd8) o h ix 0xc22c b200fc5 rfl
    live (by decide) (by decide) 10 b200fcc (by decide) (by decide)
  unfold dropOwner
  by_cases e : D r k 0x20d1f8 32 = BitVec.ofNat 32 slot.val
  · simp only [e,↓reduceIte] at d ⊢
    have w := put32 o d (.rip 0xc220) (by decide) rfl rfl 0xffffffff b200fce
      (a := 0x20d1f8) rfl (live.flow (P := StackPart 0) (.plain st)) (by decide) (by decide)
    exact ⟨_,w.dest,fun z _ => (w.regs z).trans (g z),(Flow.plain st).trans w.flow,w.value⟩
  simp only [e,↓reduceIte] at d ⊢
  exact ⟨_,d,fun z _ => g z,.plain st,stillMemLoadEq st _ _ (by decide)⟩

theorem callRootFlow_resident {a q : Word}
    (c : Sched.CallResult r k l a q (Sched.area (sp-8) 8)) (room : Cell (M r k) (sp-8))
    (resident : ∀ x : Word, Sched.area (sp-8) 8 x.toNat → ((M r l)[x]?).isSome) :
    ProcFlow r k l (StackPart sp) := by
  have b := sub8Bound room
  have lo := room.lo
  have hi := room.hi
  have frame : ∀ x, Protected x → ¬ StackPart sp x → (M r l)[x]? = (M r k)[x]? := by
    intro x hx off
    apply c.trail.frame x hx
    unfold Sched.area; unfold StackPart at off; omega
  refine ⟨c.trail.order,c.trail.quiet,c.trail.ctrl,?_,frame,?_⟩
  · intro j u v x lt _
    exact c.trail.tick j u v x lt (by unfold Sched.area; omega)
  · intro x hx live
    by_cases w : Sched.area (sp-8) 8 x.toNat
    · exact resident x w
    rw [c.trail.frame x hx w]; exact live

def exitRoot (m : Ram) (root : Word) (s : Slot) :=
  if memLoad m 0x20d1f0 32 = BitVec.ofNat 32 s.val then c6iMetalLayout.kernelPml4 else root

def CurrentWrites (sp : Word) (x : Word) := StackPart sp x ∨ RangeMask 0x20d1f0 4 x

private theorem curDrop (o : Ordinary r) (hw : Sched.Hardware r) (h : Reached r k root 0x200fd8)
    (ix : R r k 15 = num slot.val) (live : LiveTables (M r k)) (bank : Sched.Bank r k)
    (pos : R r k 4 = sp) (room : Space (M r k) sp 1)
    (boot : D r k 0x20d010 64 = c6iMetalLayout.kernelPml4) :
    ∃ l, Reached r l (exitRoot (M r k) root slot) 0x200ff7 ∧ PreservesCallee r k l ∧
      ProcFlow r k l (CurrentWrites sp) ∧
      D r l 0x20d1f0 32 = dropOwner (D r k 0x20d1f0 32) slot := by
  obtain ⟨d,st,g⟩ := ownerTest (a := 0x20d1f0) (q := 0x200ff7) o h ix 0xc211 b200fd8 rfl
    live (by decide) (by decide) 0x16 b200fdf (by decide) (by decide)
  unfold dropOwner exitRoot
  by_cases e : D r k 0x20d1f0 32 = BitVec.ofNat 32 slot.val
  case neg =>
    unfold D at e d ⊢
    simp only [e,↓reduceIte] at d ⊢
    exact ⟨_,d,fun z _ => g z,.ofFlow (.plain st),stillMemLoadEq st _ _ (by decide)⟩
  unfold D at e d ⊢
  simp only [e,↓reduceIte] at d ⊢
  have u := Dispatch.load64Step o d 0x48 (by decide) 7 (.rip 0xc028) (by decide) rfl rfl b200fe1
    (a := 0x20d010) rfl ((live.flow (P := CurrentWrites sp) (.plain st)).backed (by decide) (by decide))
  have di : R r (k+3) 7 = c6iMetalLayout.kernelPml4 :=
    u.val.trans ((stillMemLoadEq st _ _ (by decide)).trans boot)
  have g3 : PreservesCallee r k (k+3) := fun z c =>
    (u.other z (calleeFree c).2.2.2.2.1).trans (g z)
  have f : ProcFlow r k (k+3) (fun _ => False) := .ofFlow (.plain (st.trans u.still))
  have cell := (f.space room).fst
  obtain ⟨call1,cellEnd⟩ := Sched.callRoot_cell o hw ⟨u.dest,f.bank bank (by intros; contradiction)⟩ di (.inl rfl)
    (by rw [g3 4 (by unfold callee; decide),pos]) cell 0x64ff b200fe8 (by decide) (by decide)
  have f6 := (f.allow fun _ h => False.elim h).trans (callRootFlow_resident call1 cell (by
    intro x w
    unfold Sched.area at w
    have hi := cellEnd.hi
    have y := cellEnd.live (x.toNat - (sp - 8).toNat) (by omega)
    have addr : sp - 8 + BitVec.ofNat 64 (x.toNat - (sp - 8).toNat) = x := by
      apply BitVec.eq_of_toNat_eq
      rw [small_add (by omega)]
      omega
    rwa [addr] at y))
  have w := put32 o call1.atEnd.dest (.rip 0xc1f9) (by decide) rfl rfl 0xffffffff b200fed
    (a := 0x20d1f0) rfl (f6.tables live) (by decide) (by decide)
  exact ⟨_,w.dest,fun z c => (w.regs z).trans ((call1.regs z).trans (g3 z c)),
    f6.join (.ofFlow w.flow),w.value⟩

def Owners (sp : Word) (x : Word) :=
  RangeMask 0x20d1f8 4 x ∨ CurrentWrites sp x

private theorem owners (o : Ordinary r) (hw : Sched.Hardware r) (h : Reached r k root 0x200fc5)
    (ix : R r k 15 = num slot.val) (live : LiveTables (M r k)) (bank : Sched.Bank r k)
    (pos : R r k 4 = sp) (room : Space (M r k) sp 1)
    (boot : D r k 0x20d010 64 = c6iMetalLayout.kernelPml4) :
    ∃ l, Reached r l (exitRoot (M r k) root slot) 0x200ff7 ∧ PreservesCallee r k l ∧
      ProcFlow r k l (Owners sp) ∧
      D r l 0x20d1f8 32 = dropOwner (D r k 0x20d1f8 32) slot ∧
      D r l 0x20d1f0 32 = dropOwner (D r k 0x20d1f0 32) slot := by
  obtain ⟨j,d,g,f,fpu⟩ := fpuDrop o h ix live
  have b := (ProcFlow.ofFlow f).bank bank (by
    intro x w; change 0x20d1f8 ≤ x.toNat ∧ x.toNat < 0x20d1fc at w; unfold remoteByte; omega)
  have eq : D r j 0x20d1f0 32 = D r k 0x20d1f0 32 := flowMemLoadEq f _ _ (by decide) (by
    intro i lt; unfold RangeMask; rw [small_add (by change 0x20d1f0 + i < _; omega)]
    change ¬(0x20d1f8 ≤ 0x20d1f0 + i ∧ _); omega)
  have kernel : D r j 0x20d010 64 = c6iMetalLayout.kernelPml4 :=
    (flowMemLoadEq f _ _ (by decide) (by
      intro i lt; change ¬(0x20d1f8 ≤ ((0x20d010 : Word) + BitVec.ofNat 64 i).toNat ∧
        ((0x20d010 : Word) + BitVec.ofNat 64 i).toNat < 0x20d1fc)
      rw [small_add (by change 0x20d010 + i < _; omega)]; change ¬(0x20d1f8 ≤ 0x20d010 + i ∧ _); omega)).trans boot
  obtain ⟨l,d',g',f',cur⟩ := curDrop o hw d ((g 15 (by unfold callee; decide)).trans ix)
    (live.flow f) b ((g 4 (by unfold callee; decide)).trans pos) (flowSpace f room) kernel
  have saved : D r l 0x20d1f8 32 = D r j 0x20d1f8 32 := by
    apply f'.read _ _ (by decide)
    intro i lt
    unfold CurrentWrites StackPart RangeMask
    rw [small_add (by change 0x20d1f8 + i < _; omega)]
    change ¬((0x1200000 ≤ 0x20d1f8+i ∧ _) ∨ (0x20d1f0 ≤ 0x20d1f8+i ∧ 0x20d1f8+i < 0x20d1f4))
    omega
  unfold exitRoot at d' ⊢
  unfold D at eq cur ⊢
  rw [eq] at d' cur
  exact ⟨l,d',g.trans g',(ProcFlow.ofFlow f).join f',saved.trans fpu,cur⟩

def ExitRest (sp : Word) (slot : Slot) (x : Word) :=
  CwdWrites sp slot x ∨ UnmapWrites sp slot x ∨ Owners sp x ∨ Headers x ∨ RangeMask (field slot 720) 4 x
def ExitWrites (sp : Word) (slot : Slot) (x : Word) :=
  FdLifecycleMask sp slot x ∨ ExitRest sp slot x

def ProcChanges (s : Slot) (x : Word) :=
  (0x20d210 + 912*s.val + 688 ≤ x.toNat ∧ x.toNat < 0x20d210 + 912*s.val + 700) ∨
  (0x20d210 + 912*s.val + 720 ≤ x.toNat ∧ x.toNat < 0x20d210 + 912*s.val + 728) ∨
  (0x20d210 + 912*s.val + 760 ≤ x.toNat ∧ x.toNat < 0x20d210 + 912*s.val + 768)

theorem restBounds {x : Word} (w : ExitRest sp slot x) :
    StackPart sp x ∨ (0x1a00000 ≤ x.toNat) ∨ RamfsBytes x ∨
      x.toNat < 0x20d210 ∨ ∃ s, ProcChanges s x := by
  have b := fieldNat slot (j := 724) (by decide)
  have c := fieldNat slot (j := 720) (by decide)
  have d : (MappedCount slot).toNat = 0x20d210 + 912*slot.val + 760 := fieldNat slot (by decide)
  rcases w with (v|v|v)|(v|v|v)|(v|v|v)|⟨s,v⟩|v
  · exact .inl v
  · exact .inr (.inr (.inl v))
  · refine .inr (.inr (.inr (.inr ⟨slot,?_⟩)))
    unfold ProcChanges; unfold RangeMask at v; omega
  · exact .inl v
  · have := unmapPtNat slot; unfold UserLeaves RangeMask at v; exact .inr (.inl (by omega))
  · refine .inr (.inr (.inr (.inr ⟨slot,?_⟩)))
    unfold ProcChanges; unfold RangeMask at v; omega
  · change 0x20d1f8 ≤ x.toNat ∧ x.toNat < 0x20d1fc at v; omega
  · exact .inl v
  · change 0x20d1f0 ≤ x.toNat ∧ x.toNat < 0x20d1f4 at v; omega
  · refine .inr (.inr (.inr (.inr ⟨s,?_⟩)))
    have := fieldNat s (j := 688) (by decide)
    unfold ProcChanges; unfold Header RangeMask at v; omega
  · refine .inr (.inr (.inr (.inr ⟨slot,?_⟩)))
    unfold ProcChanges; unfold RangeMask at v; omega

theorem exitOffStack {x : Word} (lo : 0x1200000 ≤ sp.toNat)
    (ge : sp.toNat ≤ x.toNat) (hi : x.toNat < 0x1600000) : ¬ ExitWrites sp slot x := by
  rintro (w|w)
  · have b := cleanupBounds (slot := slot) (sp := sp) (.inl w)
    unfold StackPart at b; omega
  · rcases restBounds w with v|v|v|v|⟨s,v⟩
    · exact Nat.not_lt_of_ge ge v.2
    · omega
    · unfold RamfsBytes at v; omega
    · omega
    · unfold ProcChanges at v; omega

theorem restOffFd (s : Slot) (j : Fin 32) (i : Nat) (lt : i < 4) :
    ¬ ExitRest sp slot (fdAddr s j + BitVec.ofNat 64 i) := by
  have := fdAddr_val s j
  have := fdAddr_bounds s j
  intro w
  have b := restBounds w
  unfold StackPart RamfsBytes ProcChanges at b
  rw [small_add (by omega)] at b
  rcases b with v|v|v|v|⟨u,v⟩
  · omega
  · omega
  · omega
  · omega
  · by_cases h : s.val < u.val <;> omega

def PreservedAuthority (m m' : Ram) :=
  ∀ (s : Slot) (off : Nat), off = 704 ∨ off = 708 ∨ off = 712 →
    memLoad m' (field s off) 32 = memLoad m (field s off) 32

theorem authorityExit (f : ProcFlow r k l (ExitWrites sp slot)) :
    PreservedAuthority (M r k) (M r l) := by
  intro s off ok
  have := fieldNat s (j := off) (by omega)
  apply f.read _ _ (by omega)
  intro i hi
  have := small_add (a := field s off) (i := i) (by omega)
  rintro (w|w)
  · have b := cleanupBounds (slot := slot) (sp := sp) (.inl w)
    unfold StackPart at b
    by_cases h : s.val < slot.val <;> omega
  · have b := restBounds w
    unfold StackPart RamfsBytes ProcChanges at b
    rcases b with v|v|v|v|⟨u,v⟩
    · omega
    · omega
    · omega
    · omega
    · by_cases h : s.val < u.val <;> by_cases e : s.val = u.val <;> omega

theorem ProcFlow.fdReads (f : ProcFlow r k l P) (s : Slot) (j : Fin 32)
    (off : ∀ i < 4, ¬ P (fdAddr s j + BitVec.ofNat 64 i)) :
    fdOfile (M r l) s j = fdOfile (M r k) s j ∧ fdFlags (M r l) s j = fdFlags (M r k) s j := by
  have := fdAddr_bounds s j
  constructor
  · exact congrArg BitVec.toNat (f.read _ 16 (by omega) (fun i hi => off i (by omega)))
  · unfold fdFlags; rw [fdFlagsAddr_eq]
    refine f.read _ _ (by rw [← fdFlagsAddr_eq, fdFlagsAddr_val]; omega) ?_
    intro i hi
    rw [BitVec.add_assoc, show (2 : Word) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
    exact off (2+i) (by omega)

theorem ProcFlow.confined (f : ProcFlow r k l P)
    (off : ∀ s j i, i < 4 → ¬ P (fdAddr s j + BitVec.ofNat 64 i))
    (cf : ConfinedFds (M r k)) : ConfinedFds (M r l) := by
  intro s j d wr ref
  obtain ⟨a,b⟩ := f.fdReads s j (off s j)
  rw [a] at ref; rw [b]; exact cf s j d wr ref

theorem ClosedFds.confined {m m' : Ram} (e : ClosedFds m m' slot)
    (cf : ConfinedFds m) : ConfinedFds m' := by
  intro s j d wr ref
  by_cases eq : s = slot
  · subst s; rw [(e.1 j).1] at ref; omega
  obtain ⟨a,b⟩ := e.2 s eq j
  rw [a] at ref; rw [b]; exact cf s j d wr ref

theorem ClosedFds.after {m : Ram} (e : ClosedFds m (M r k) slot)
    (f : ProcFlow r k l (ExitRest sp slot)) : ClosedFds m (M r l) slot := by
  have read := fun s j => f.fdReads s j (restOffFd s j)
  exact ⟨fun j => ⟨(read slot j).1.trans (e.1 j).1,(read slot j).2.trans (e.1 j).2⟩,
    fun s ne j => ⟨(read s j).1.trans (e.2 s ne j).1,(read s j).2.trans (e.2 s ne j).2⟩⟩

theorem ClosedFds.before (e : ClosedFds (M r k) (M r l) slot)
    (f : Flow r u k (StackPart sp)) : ClosedFds (M r u) (M r l) slot :=
  ⟨e.1,fun s ne j => ⟨(e.2 s ne j).1.trans (fdReadPreserved_stack f s j).1,
    (e.2 s ne j).2.trans (fdReadPreserved_stack f s j).2⟩⟩

theorem ExitWrites.grow {z x : Word} (le : sp.toNat ≤ z.toNat)
    (w : ExitWrites sp slot x) : ExitWrites z slot x := by
  have inc : StackPart sp x → StackPart z x := fun t => ⟨t.1,Nat.lt_of_lt_of_le t.2 le⟩
  unfold ExitWrites FdLifecycleMask ExitRest CwdWrites UnmapWrites Owners CurrentWrites at *
  exact w.imp (Or.imp_left inc) (Or.imp (Or.imp_left inc)
    (Or.imp (Or.imp_left inc) (Or.imp_left (Or.imp_right (Or.imp_left inc)))))

theorem exitStack (f : Flow r k l (StackPart sp)) : ProcFlow r k l (ExitWrites sp slot) :=
  .ofFlow (f.allow fun _ w => .inl (.inl w))

private theorem exitLeave {j : Nat} (o : Ordinary r) (h : Reached r k root 0x201077)
    (ptr : R r k 4 = exitSp sp) (saved : Words (M r k) (exitSp sp) (exitWords r j ret))
    (low : ret.toNat < 2^32) (r12 : R r k 12 = R r j 12) (r13 : R r k 13 = R r j 13) :
    Reached r (k+6) root ret ∧ R r (k+6) 4 = sp+8 ∧
    (∀ z, callee z → z ≠ 4 → R r (k+6) z = R r j z) ∧ Still r k (k+6) := by
  unfold exitSp exitWords at saved
  have p0 := add64Imm8Step o h 0x48 0xc4 8 (by decide) rfl rfl b201077
  have pos0 : R r (k+1) 4 = sp-8-8-8-8 := by
    have v : R r (k+1) 4 = R r k 4 + 8 := p0.val
    rw [v,ptr]; exact BitVec.sub_add_cancel _ _
  have w0 := (saved.rest).above (mem' := M r (k+1)) (.plain p0.still.frame)
  rw [BitVec.sub_add_cancel] at w0
  have p1 := pop o p0.dest pos0 w0.first 0x5b (by unfold PopOpcode; decide) (by decide) b20107b
  have pos1 := p1.ptr.trans (BitVec.sub_add_cancel _ 8)
  have w1 := w0.rest.above (mem' := M r (k+2)) (.plain p1.still.frame)
  rw [BitVec.sub_add_cancel] at w1
  have p2 := popHi o p1.dest pos1 w1.first 0x5e (by unfold PopOpcode; decide) (by decide) b20107c
  have pos2 := p2.ptr.trans (BitVec.sub_add_cancel _ 8)
  have w2 := w1.rest.above (mem' := M r (k+3)) (.plain p2.still.frame)
  rw [BitVec.sub_add_cancel] at w2
  have p3 := popHi o p2.dest pos2 w2.first 0x5f (by unfold PopOpcode; decide) (by decide) b20107e
  have pos3 := p3.ptr.trans (BitVec.sub_add_cancel _ 8)
  have w3 := w2.rest.above (mem' := M r (k+4)) (.plain p3.still.frame)
  rw [BitVec.sub_add_cancel] at w3
  have p4 := pop o p3.dest pos3 w3.first 0x5d (by unfold PopOpcode; decide) (by decide) b201080
  have pos4 := p4.ptr.trans (BitVec.sub_add_cancel _ 8)
  have w4 := w3.rest.above (mem' := M r (k+5)) (.plain p4.still.frame)
  rw [BitVec.sub_add_cancel] at w4
  have end1 := leave o p4.dest pos4 w4.first low b201081
  refine ⟨end1.dest,end1.val,?_,(((((p0.still.trans p1.still).trans p2.still).trans p3.still).trans p4.still).trans end1.still)⟩
  intro z c ne
  rw [callee_saved_mem] at c
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (end1.other 3 (by decide)).trans ((p4.regs 3 (by decide) (by decide)).trans ((p3.regs 3 (by decide) (by decide)).trans ((p2.regs 3 (by decide) (by decide)).trans (p1.val))))
  · contradiction
  · exact (end1.other 5 (by decide)).trans (p4.val)
  · exact ((end1.other 12 (by decide)).trans ((p4.regs 12 (by decide) (by decide)).trans ((p3.regs 12 (by decide) (by decide)).trans ((p2.regs 12 (by decide) (by decide)).trans ((p1.regs 12 (by decide) (by decide)).trans (p0.other 12 (by decide))))))).trans r12
  · exact ((end1.other 13 (by decide)).trans ((p4.regs 13 (by decide) (by decide)).trans ((p3.regs 13 (by decide) (by decide)).trans ((p2.regs 13 (by decide) (by decide)).trans ((p1.regs 13 (by decide) (by decide)).trans (p0.other 13 (by decide))))))).trans r13
  · exact (end1.other 14 (by decide)).trans ((p4.regs 14 (by decide) (by decide)).trans ((p3.regs 14 (by decide) (by decide)).trans (p2.val)))
  · exact (end1.other 15 (by decide)).trans ((p4.regs 15 (by decide) (by decide)).trans (p3.val))

def ExitTrace (r : KernelRun) (k l : Nat) (root sp : Word) (slot : Slot) (status : BitVec 32) :=
  ∃ a b c d e f, k ≤ a ∧ ClosedFds (M r k) (M r a) slot ∧
    CwdDropped r a b root sp slot ∧
    Unmapped r (b+2) c root 0x200fc5 (sp-8) slot ∧
    D r d 0x20d1f8 32 = dropOwner (D r c 0x20d1f8 32) slot ∧
    D r d 0x20d1f0 32 = dropOwner (D r c 0x20d1f0 32) slot ∧
    c ≤ d ∧ ChildVisits r (d+2) slot 16 e ∧
    D r (e+1) (field slot 720) 32 = status ∧ ExitDisposition r (e+1) f slot ∧ f = l ∧
    ProcFlow r b c (UnmapWrites sp slot) ∧ ProcFlow r c d (Owners sp) ∧
    Flow r d e Headers ∧ Flow r e (e+1) (RangeMask (field slot 720) 4) ∧
    Flow r (e+1) f (Header slot) ∧ D r c 0x20d1f8 32 = D r k 0x20d1f8 32 ∧
    D r c 0x20d1f0 32 = D r k 0x20d1f0 32 ∧ sp.toNat + 8 ≤ 0x1600000

private theorem exitBody (o : Ordinary r) (hw : Sched.Hardware r) (h : Reached r k root 0x200f96)
    (ptr : R r k 4 = sp) (room : Space (M r k) sp 10) (hi : sp.toNat + 8 ≤ 0x1600000)
    (di : R r k 7 = proc slot) (bx : R r k 3 = proc slot) (ix : R r k 15 = num slot.val)
    (e : ExitReady r k root slot) :
    ∃ l, Reached r l (exitRoot (M r k) root slot) 0x201077 ∧ PreservesCallee r k l ∧
      ProcFlow r k l (ExitWrites sp slot) ∧ ClosedFds (M r k) (M r l) slot ∧
      ExitTrace r k l root sp slot ((R r k 14).setWidth 32) ∧
      D r l (field slot 720) 32 = (R r k 14).setWidth 32 := by
  have c3 : callee 3 := by unfold callee; decide
  have c4 : callee 4 := by unfold callee; decide
  obtain ⟨a,da,ga,fa,closed⟩ := closeFds o h ptr room di e
  obtain ⟨b,db,gb,fb,cwd⟩ := dropCwd o da ((ga 4 c4).trans ptr)
    (flowSpace fa (room.limit (by decide))) ((ga 3 c3).trans bx) (e.live.flow fa) e
  have pre : Flow r k b (Cleanup sp slot) := fa.join fb
  have g := ga.trans gb
  obtain ⟨c,un,gc,fc,rt⟩ := unmapCall o hw db ((g 4 c4).trans ptr)
    (flowSpace pre (room.limit (by decide))) ((g 3 c3).trans bx) hi pre e
  have f := (ProcFlow.ofFlow pre).join fc
  have before : ∀ a : Word, a.toNat + 8 ≤ 0x20d210 → ∀ n : Nat, n ≤ 64 → D r c a n = D r k a n := by
    intro addr lt n hn
    refine (fc.read addr n (by omega) ?_).trans (cleanupBoot pre _ _ (by omega))
    intro i h
    have := small_add (a := addr) (i := i) (by omega)
    have t : (MappedCount slot).toNat = 0x20d210 + 912*slot.val + 760 := fieldNat slot (by decide)
    exact unmapAway (by omega) (by unfold RangeMask; omega)
  have g' := g.trans gc
  obtain ⟨d,dd,gd,fd,fpu,cur⟩ := owners o hw un.back.dest
    ((g' 15 (by unfold callee; decide)).trans ix) (f.tables e.live) un.bank ((g' 4 c4).trans ptr)
    (f.space (room.limit (by decide))) ((before _ (by decide) _ (by decide)).trans e.boot)
  have rootEq : exitRoot (M r c) (unmapRoot (M r (b+2)) root slot) slot = exitRoot (M r k) root slot := by
    have curEq := before 0x20d1f0 (by decide) 32 (by decide)
    unfold D at curEq; rw [rt]; unfold exitRoot unmapRoot; rw [curEq]; split <;> rfl
  rw [rootEq] at dd
  have g'' := g'.trans gd
  have live := fd.tables (f.tables e.live)
  obtain ⟨j,dj,gj,fj,trace⟩ := children o dd ((g'' 3 c3).trans bx) live
  have keep := g''.trans gj
  have v := saveStatus o dj ((keep 3 c3).trans bx) (live.flow fj)
  obtain ⟨l,dl,gl,fl,dis⟩ := dispose o v.dest
    ((v.regs 3).trans ((keep 3 c3).trans bx)) ((live.flow fj).flow v.flow)
  have status := v.value.trans (congrArg (BitVec.setWidth 32) (keep 14 (by unfold callee; decide)))
  have post : ProcFlow r a l (ExitRest sp slot) :=
    (((((ProcFlow.ofFlow (fb.allow fun _ => Or.inl)).trans
      (fc.allow fun _ x => .inr (.inl x))).trans
      (fd.allow fun _ x => .inr (.inr (.inl x)))).trans
      (.ofFlow (fj.allow fun _ x => .inr (.inr (.inr (.inl x)))))).trans
      (.ofFlow (v.flow.allow fun _ x => .inr (.inr (.inr (.inr x)))))).trans
      (.ofFlow (fl.allow fun _ x => .inr (.inr (.inr (.inl ⟨slot,x⟩)))))
  refine ⟨l,dl,(keep.trans (fun z _ => v.regs z)).trans gl,
    (ProcFlow.ofFlow fa).join post,closed.after post,
    ⟨a,b,c,d,j,l,fa.order,closed,cwd,un,fpu,cur,fd.order,trace,status,dis,rfl,fc,fd,fj,v.flow,fl,
      before _ (by decide) _ (by decide),before _ (by decide) _ (by decide),hi⟩,?_⟩
  have := fieldNat slot (j := 688) (by decide)
  have := fieldNat slot (j := 720) (by decide)
  refine (flowMemLoadEq fl _ _ (by omega) ?_).trans status
  intro i hi; unfold Header RangeMask; rw [small_add (by omega)]; omega

structure ProcExited (r : KernelRun) (k l : Nat) (root ret sp : Word) (slot : Slot) : Prop where
  back : ProcBack r k l (exitRoot (M r k) root slot) ret sp (ExitWrites sp slot)
  closed : ClosedFds (M r k) (M r l) slot
  status : D r l (field slot 720) 32 = (R r k 6).setWidth 32
  entry : Flow r k (k+13) (StackPart sp)
  trace : ∃ j, ExitTrace r (k+13) j root (exitSp sp) slot ((R r k 6).setWidth 32) ∧
    l = j+6 ∧ Still r j l

theorem proc_exit (o : Ordinary r) (hw : Sched.Hardware r) (h : Reached r k root 0x200f70)
    (ptr : R r k 4 = sp) (top : Contains (M r k) sp ret) (room : Space (M r k) sp 15)
    (low : ret.toNat < 2^32) (di : R r k 7 = proc slot) (e : ExitReady r k root slot) :
    ∃ l, ProcExited r k l root ret sp slot := by
  have v := exitEnter o h ptr top room di
  have cell : Cell (M r k) (exitSp sp) := room.rest.rest.rest.rest.fst
  have space : Space (M r k) (exitSp sp) 10 := room.rest.rest.rest.rest.rest
  obtain ⟨l,d,g,f,closed,trace,status⟩ := exitBody o hw v.dest v.ptr (flowSpace v.flow space)
    cell.hi v.di v.bx v.ix (e.stack v.flow top.hi)
  have saved := f.saved v.saved (fun _ ge hi => exitOffStack cell.lo ge hi)
  obtain ⟨endpc,rsp,callee',st⟩ := exitLeave o d ((g 4 (by unfold callee; decide)).trans v.ptr)
    saved low ((g 12 (by unfold callee; decide)).trans v.keep12)
    ((g 13 (by unfold callee; decide)).trans v.keep13)
  have cur := stackRead v.flow 0x20d1f0 32 (by decide)
  unfold D at cur; unfold exitRoot at endpc; rw [cur] at endpc
  have le : (exitSp sp).toNat ≤ sp.toNat :=
    sub8_le room.rest.rest.rest.rest.fst (sub8_le room.rest.rest.rest.fst
      (sub8_le room.rest.rest.fst (sub8_le room.rest.fst (sub8_le room.fst (Nat.le_refl _)))))
  have := fieldNat slot (j := 720) (by decide)
  rw [v.status] at trace status
  exact ⟨l+6,⟨endpc,rsp,callee',((exitStack v.flow).trans (f.allow fun _ => ExitWrites.grow le)).trans
    (.ofFlow (.plain st))⟩,(closed.before v.flow).after (sp := sp) (.ofFlow (.plain st)),
    (stillMemLoadEq st _ _ (by omega)).trans status,v.flow,⟨l,trace,rfl,st⟩⟩

theorem procExit_preserves_confinedFds (e : ProcExited r k l root ret sp slot)
    (cf : ConfinedFds (M r k)) : ConfinedFds (M r l) := e.closed.confined cf

theorem procExit_preserves_authority (e : ProcExited r k l root ret sp slot) :
    PreservedAuthority (M r k) (M r l) := authorityExit e.back.flow

private def ExitTail (slot : Slot) (x : Word) :=
  Headers x ∨ RangeMask (field slot 720) 4 x

private theorem tailLimits {x : Word} (w : ExitTail slot x) :
    0x20d210 ≤ x.toNat ∧ x.toNat < 0x222ae0 ∧
    (x.toNat < 0x20d210 + 912*slot.val + 724 ∨
     0x20d210 + 912*slot.val + 768 ≤ x.toNat) := by
  rcases w with ⟨s,w⟩|w
  · have := fieldNat s (j := 688) (by decide)
    unfold Header RangeMask at w
    by_cases h : s.val ≤ slot.val <;> omega
  · have := fieldNat slot (j := 720) (by decide)
    unfold RangeMask at w
    omega

private theorem afterOwners {x : Word} (hi : sp.toNat + 8 ≤ 0x1600000)
    (w : Owners sp x ∨ ExitTail slot x) :
    x.toNat < 0x1600000 ∧ (x.toNat < 0x20d210 + 912*slot.val + 724 ∨
     0x20d210 + 912*slot.val + 768 ≤ x.toNat) := by
  rcases w with (v|v|v)|v
  · change 0x20d1f8 ≤ x.toNat ∧ x.toNat < 0x20d1fc at v; omega
  · unfold StackPart at v; omega
  · change 0x20d1f0 ≤ x.toNat ∧ x.toNat < 0x20d1f4 at v; omega
  · have := tailLimits v; omega

theorem procExit_final (e : ProcExited r k l root ret sp slot) :
    D r l (field slot 724) 32 = 0 ∧ D r l (MappedCount slot) 64 = 0 ∧
    ClearedLeaves (M r l) slot 32768 ∧
    D r l 0x20d1f8 32 = dropOwner (D r k 0x20d1f8 32) slot ∧
    D r l 0x20d1f0 32 = dropOwner (D r k 0x20d1f0 32) slot ∧
    (Freed (M r l) slot ∨ D r l (field slot 688) 32 = 3) := by
  obtain ⟨j,tr,_,st⟩ := e.trace
  obtain ⟨a,b,c,d,m,t,_,_,cwd,un,fpu,cur,_,_,_,dis,rfl,fc,fd,fj,v,fl,fo,co,hi⟩ := tr
  have tail : Flow r d l (ExitTail slot) :=
    ((fj.join v).trans (fl.allow fun _ w => .inl ⟨slot,w⟩)).trans (.plain st)
  have post := fd.join (.ofFlow tail)
  have pos := fieldNat slot (j := 724) (by decide)
  have count : (MappedCount slot).toNat = 0x20d210 + 912*slot.val + 760 :=
    fieldNat slot (by decide)
  have drop : ∀ a : Word, a.toNat + 4 ≤ 0x20d210 → D r l a 32 = D r d a 32 := by
    intro x hx
    apply flowMemLoadEq tail _ _ (by omega)
    intro i lt hit
    have := (tailLimits hit).1
    rw [small_add (by omega)] at this; omega
  refine ⟨((fc.join post).read _ _ (by omega) ?_).trans cwd.1,
    (post.read _ _ (by omega) ?_).trans un.count,post.keepLeaves ?_ un.clear,
    (drop _ (by decide)).trans (fpu.trans (congrArg (fun w => dropOwner w slot)
      (fo.trans (stackRead e.entry _ _ (by decide))))),
    (drop _ (by decide)).trans (cur.trans (congrArg (fun w => dropOwner w slot)
      (co.trans (stackRead e.entry _ _ (by decide))))),?_⟩
  · intro i lt
    have := small_add (a := field slot 724) (i := i) (by omega)
    rintro (w|w)
    · exact unmapAway (by omega) (by unfold RangeMask; omega) w
    · have := afterOwners hi w; omega
  · intro i lt w
    have := small_add (a := MappedCount slot) (i := i) (by omega)
    have := afterOwners hi w; omega
  · intro x w hit
    have := afterOwners hi w
    have := unmapPtNat slot
    unfold UserLeaves RangeMask at hit; omega
  · have := fieldNat slot (j := 688) (by decide)
    have := fieldNat slot (j := 696) (by decide)
    rcases dis with ⟨_,z,p⟩|⟨_,z,_⟩
    · exact .inl ⟨(stillMemLoadEq st _ _ (by omega)).trans z,
        (stillMemLoadEq st _ _ (by omega)).trans p⟩
    · exact .inr ((stillMemLoadEq st _ _ (by omega)).trans z)

end Channel
end JobChannel.HTTPS.Agent.Low
