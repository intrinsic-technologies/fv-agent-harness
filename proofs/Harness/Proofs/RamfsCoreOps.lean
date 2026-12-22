import X86Proofs.Instructions.Nop.Triple
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Add.Generated.AccImm32.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.And.Generated.Imm32.Triple
import Harness.Proofs.FdLifecycle
import X86Proofs.Instructions.Cmp.Generated.MR.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart)

namespace Ramfs.Pinned

def ramfs_perm : List UInt8 := [
  0x55,
  0x48, 0x89, 0xe5,
  0x8b, 0x47, 0x10,
  0x89, 0xc1,
  0xc1, 0xe9, 0x06,
  0x39, 0x77, 0x14,
  0x0f, 0x45, 0xc8,
  0x21, 0xd1,
  0x83, 0xe1, 0x07,
  0x31, 0xc0,
  0x39, 0xd1,
  0x0f, 0x94, 0xc0,
  0x5d,
  0xc3]

def fill_stat_inode : List UInt8 := [
  0x55,
  0x48, 0x89, 0xe5,
  0x89, 0xf0,
  0x48, 0x69, 0xc0, 0x68, 0x20, 0x00, 0x00,
  0x48, 0xc7, 0x07, 0x01, 0x00, 0x00, 0x00,
  0x48, 0x8b, 0x88, 0xe0, 0x2a, 0x22, 0x00,
  0x48, 0x89, 0x4f, 0x08,
  0x8b, 0x88, 0xf0, 0x2a, 0x22, 0x00,
  0x89, 0x4f, 0x10,
  0x8b, 0x90, 0xf4, 0x2a, 0x22, 0x00,
  0x89, 0x57, 0x14,
  0x81, 0xe1, 0x00, 0xf0, 0x00, 0x00,
  0x81, 0xf9, 0x00, 0x40, 0x00, 0x00,
  0x75, 0x04,
  0x31, 0xc0,
  0xeb, 0x07,
  0x48, 0x8b, 0x80, 0xe8, 0x2a, 0x22, 0x00,
  0x48, 0x89, 0x47, 0x18,
  0x5d,
  0xc3]

def dir_has_children : List UInt8 := [
  0x55,
  0x48, 0x89, 0xe5,
  0xb1, 0x01,
  0xba, 0x01, 0x00, 0x00, 0x00,
  0xb8, 0x64, 0x4b, 0x22, 0x00,
  0xeb, 0x2e,
  0x66, 0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x48, 0x81, 0xfa, 0xff, 0x00, 0x00, 0x00,
  0x48, 0x8d, 0x72, 0x01,
  0x0f, 0x92, 0xc1,
  0x48, 0x05, 0x68, 0x20, 0x00, 0x00,
  0x48, 0x89, 0xf2,
  0x48, 0x81, 0xfe, 0x00, 0x01, 0x00, 0x00,
  0x74, 0x11,
  0x48, 0x83, 0x78, 0xe4, 0x00,
  0x74, 0xd9,
  0x83, 0x38, 0x00,
  0x74, 0xd4,
  0x39, 0x78, 0xfc,
  0x75, 0xcf,
  0x0f, 0xb6, 0xc1,
  0x83, 0xe0, 0x01,
  0x5d,
  0xc3]

def inode_alloc : List UInt8 := [
  0x55,
  0x48, 0x89, 0xe5,
  0x41, 0x57,
  0x41, 0x56,
  0x41, 0x55,
  0x41, 0x54,
  0x53,
  0x48, 0x83, 0xec, 0x18,
  0x89, 0x4d, 0xcc,
  0x89, 0x55, 0xd0,
  0x89, 0x7d, 0xd4,
  0x48, 0xc7, 0xc0, 0xe4, 0xff, 0xff, 0xff,
  0x48, 0x83, 0x3d, 0x57, 0x57, 0x22, 0x00, 0xff,
  0x0f, 0x84, 0xcc, 0x00, 0x00, 0x00,
  0x49, 0x89, 0xf4,
  0x41, 0xbe, 0x01, 0x00, 0x00, 0x00,
  0x41, 0xbf, 0x70, 0x4b, 0x22, 0x00,
  0x66, 0x90,
  0x49, 0x69, 0xde, 0x68, 0x20, 0x00, 0x00,
  0x4c, 0x8b, 0xab, 0xe0, 0x2a, 0x22, 0x00,
  0x4d, 0x85, 0xed,
  0x0f, 0x85, 0x81, 0x00, 0x00, 0x00,
  0x48, 0x8d, 0xbb, 0xe0, 0x2a, 0x22, 0x00,
  0x48, 0x89, 0x7d, 0xc0,
  0xba, 0x68, 0x20, 0x00, 0x00,
  0x31, 0xf6,
  0xe8, 0x22, 0x33, 0x00, 0x00,
  0x48, 0x8b, 0x05, 0x0b, 0x57, 0x22, 0x00,
  0x48, 0x8b, 0x4d, 0xc0,
  0x48, 0x89, 0x01,
  0x48, 0xff, 0xc0,
  0x48, 0x89, 0x05, 0xfa, 0x56, 0x22, 0x00,
  0x8b, 0x45, 0xd0,
  0x89, 0x83, 0xf0, 0x2a, 0x22, 0x00,
  0x8b, 0x45, 0xcc,
  0x89, 0x83, 0xf4, 0x2a, 0x22, 0x00,
  0x8b, 0x45, 0xd4,
  0x89, 0x83, 0xf8, 0x2a, 0x22, 0x00,
  0xc7, 0x83, 0xfc, 0x2a, 0x22, 0x00, 0x01, 0x00, 0x00, 0x00,
  0x31, 0xc0,
  0x0f, 0x1f, 0x00,
  0x41, 0x0f, 0xb6, 0x0c, 0x04,
  0x84, 0xc9,
  0x74, 0x12,
  0x41, 0x88, 0x0c, 0x07,
  0x48, 0xff, 0xc0,
  0x48, 0x83, 0xf8, 0x3c,
  0x75, 0xea,
  0xb8, 0x3c, 0x00, 0x00, 0x00,
  0x89, 0xc0,
  0xc6, 0x84, 0x03, 0x08, 0x2b, 0x22, 0x00, 0x00,
  0x4c, 0x89, 0xf0,
  0x4d, 0x85, 0xed,
  0x74, 0x1e,
  0x49, 0xff, 0xc6,
  0x49, 0x81, 0xc7, 0x68, 0x20, 0x00, 0x00,
  0x49, 0x81, 0xfe, 0x00, 0x01, 0x00, 0x00,
  0x0f, 0x85, 0x4c, 0xff, 0xff, 0xff,
  0x48, 0xc7, 0xc0, 0xe4, 0xff, 0xff, 0xff,
  0x48, 0x83, 0xc4, 0x18,
  0x5b,
  0x41, 0x5c,
  0x41, 0x5d,
  0x41, 0x5e,
  0x41, 0x5f,
  0x5d,
  0xc3]

end Ramfs.Pinned

namespace Ramfs
private theorem b203250 : Slice 0x203250 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b203251 : Slice 0x203251 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b203254 : Slice 0x203254 [0x8b, 0x47, 0x10] := by constructor; decide; decide; kernel_rfl
private theorem b203257 : Slice 0x203257 [0x89, 0xc1] := by constructor; decide; decide; kernel_rfl
private theorem b203259 : Slice 0x203259 [0xc1, 0xe9, 0x06] := by constructor; decide; decide; kernel_rfl
private theorem b20325c : Slice 0x20325c [0x39, 0x77, 0x14] := by constructor; decide; decide; kernel_rfl
private theorem b20325f : Slice 0x20325f [0x0f, 0x45, 0xc8] := by constructor; decide; decide; kernel_rfl
private theorem b203262 : Slice 0x203262 [0x21, 0xd1] := by constructor; decide; decide; kernel_rfl
private theorem b203264 : Slice 0x203264 [0x83, 0xe1, 0x07] := by constructor; decide; decide; kernel_rfl
private theorem b203267 : Slice 0x203267 [0x31, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b203269 : Slice 0x203269 [0x39, 0xd1] := by constructor; decide; decide; kernel_rfl
private theorem b20326b : Slice 0x20326b [0x0f, 0x94, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b20326e : Slice 0x20326e [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b20326f : Slice 0x20326f [0xc3] := by constructor; decide; decide; kernel_rfl

variable {r : KernelRun} {k l : Nat} {root sp ret a p : Word}

abbrev Slot := Fin 256
def inodeAt (i : Slot) : Word := num (0x222ae0 + 8296 * i.val)
def generation (m : Ram) (i : Slot) := memLoad m (inodeAt i) 64
def sizeWord (m : Ram) (i : Slot) := memLoad m (inodeAt i + 8) 64
def fileSize (m : Ram) (i : Slot) := (sizeWord m i).toNat
def mode (m : Ram) (i : Slot) := memLoad m (inodeAt i + 16) 32
def owner (m : Ram) (i : Slot) := memLoad m (inodeAt i + 20) 32
def parent (m : Ram) (i : Slot) := memLoad m (inodeAt i + 24) 32
def links (m : Ram) (i : Slot) := memLoad m (inodeAt i + 28) 32
def blockNo (m : Ram) (i : Slot) (j : Nat) :=
  (memLoad m (inodeAt i + num (104 + 4*j)) 32).toNat

theorem inodeAt_val (i : Slot) :
    (inodeAt i).toNat = 0x222ae0 + 8296 * i.val := by
  unfold inodeAt num
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]

def Resident (m : Ram) : Prop :=
  ∀ x : Word, 0x222ae0 ≤ x.toNat → x.toNat < 0x629300 → (m[x]?).isSome

theorem Resident.flow {P : Word → Prop} (live : Resident (r.state k).cpu.external)
    (f : Flow r k l P) : Resident (r.state l).cpu.external :=
  fun x lo hi => f.live x (.inl (by omega)) (live x lo hi)

theorem Resident.backed {m : Ram} {n : Nat} (live : Resident m)
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat + n ≤ 0x629300) : Backed m a n := by
  refine ⟨by omega, Nat.le_trans hi (by decide), ?_⟩
  intro j hj
  have := Pipes.small_add (a := a) (i := j) (by omega)
  exact live _ (by omega) (by omega)

theorem stackLoad (f : Flow r k l (StackPart sp)) (a : Word) (n : Nat)
    (hi : a.toNat + n/8 ≤ 0x1200000) :
    memLoad (r.state l).cpu.external a n = memLoad (r.state k).cpu.external a n := by
  apply flowMemLoadEq f _ _ (by omega)
  intro j hj hx
  have := Pipes.small_add (a := a) (i := j) (by omega)
  have := hx.1
  omega

def perm (mode uid caller want : BitVec 32) : Word :=
  if ((if uid = caller then mode >>> 6 else mode) &&& 7) &&& want = want then 1 else 0

private theorem shrMode (o : Ordinary r) (h : Reached r k root 0x203259) :
    Changed r k root 0x20325c 1 ((lo (stage r k) 1 >>> 6).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_, edge, e⟩ := plain h 0x20325c
    (shr_r32_imm8_effect_step 0x203259 0xe9 6 rfl rfl)
    (shr_r32_imm8_effect_exact 0x203259 0xe9 6 rfl rfl) h.pc b203259 rfl rfl
  exact Fetched.change edge o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1, .flags, .rip]; simp; exact ne) rfl

theorem cmpMemReg (o : Ordinary r) (h : Reached r k root p)
    (src : BitVec 3) (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (part : Slice p (0x39 :: am.modrm src :: am.tail))
    (eq : am.addr (stage r k) (p + num (2 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 4) :
    Retained r k root (p + num (2 + am.tail.length)) ∧
    flags (stage r (k + 1)) =
      cmpSpec (memLoad (r.state k).cpu.external a 32) (lo (stage r k) (gprNumber 0 0 src)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  rw [← eq] at rd ⊢
  have b := rd.busData
  let addr := am.addr (stage r k) (p + num (2 + am.tail.length))
  obtain ⟨t, edge, e⟩ := plain h (p + num (2 + am.tail.length))
    (cmp_m32_r32_effect_step_data p src am hv hx hb)
    (cmp_m32_r32_effect_exact_data p src am hv hx hb) ⟨h.pc, b.limit, b⟩ part rfl rfl
  refine ⟨Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result edge o).next o]
  have z : flags t = cmpSpec (memLoad (stage r k).external addr 32)
      (lo (stage r k) (gprNumber 0 0 src)) := exactFlags e.flags
  change flags t = _
  rw [z, Backed.load (n := 32) b, stage_ram]

private theorem cmovMode (o : Ordinary r) (h : Reached r k root 0x20325f) :
    Changed r k root 0x203262 1
      ((if cc (stage r k) 5 then lo (stage r k) 0 else lo (stage r k) 1).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_, edge, e⟩ := plain h 0x203262
    (cmov_r32_r32_effect_step 0x20325f 5 0xc8 rfl (cc (stage r k) 5))
    (cmov_r32_r32_effect_exact 0x20325f 5 0xc8 rfl (cc (stage r k) 5))
    ⟨h.pc, rfl⟩ b20325f rfl rfl
  exact Fetched.change edge o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1, .rip]; simp; exact ne) rfl

private theorem andWant (o : Ordinary r) (h : Reached r k root 0x203262) :
    Changed r k root 0x203264 1 ((lo (stage r k) 1 &&& lo (stage r k) 2).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_, edge, e⟩ := plain h 0x203264
    (and_r32_r32_effect_step 0x203262 0xd1 rfl)
    (and_r32_r32_effect_exact 0x203262 0xd1 rfl) h.pc b203262 rfl rfl
  exact Fetched.change edge o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1, .flags, .rip]; simp; exact ne) rfl

theorem and32Imm (o : Ordinary r) (h : Reached r k root p)
    (modrm : UInt8) (imm : BitVec 8) (hm : modrmMod modrm = 3) (hr : modrmReg modrm = 4)
    (part : Slice p (0x83 :: modrm :: immBytes 8 imm)) :
    let dst := gprNumber 0 0 (modrmRm modrm)
    Changed r k root (p+3) dst ((lo (stage r k) dst &&& imm.signExtend 32).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_, edge, e⟩ := plain h (p+3)
    (and_r32_imm8_effect_step p modrm imm hm hr)
    (and_r32_imm8_effect_exact p modrm imm hm hr) h.pc part rfl rfl
  exact Fetched.change edge o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _, .flags, .rip]; simp; exact ne) rfl

private theorem cmpWant (o : Ordinary r) (h : Reached r k root 0x203269) :
    Retained r k root 0x20326b ∧ flags (stage r (k+1)) =
      cmpSpec (lo (stage r k) 1) (lo (stage r k) 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_, edge, e⟩ := plain h 0x20326b
    (cmp_r32_r32_effect_step 0x203269 0xd1 rfl)
    (cmp_r32_r32_effect_exact 0x203269 0xd1 rfl) h.pc b203269 rfl rfl
  refine ⟨Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result edge o).next o]
  exact exactFlags e.flags

private theorem permAlgebra (md uid caller want : BitVec 32) :
    mergeGPR 8 (if (((if !(uid == caller) then md else md >>> 6) &&& want) &&& 7 == want)
      then 1#8 else 0#8) (0#64) = perm md uid caller want := by
  have mask (v : BitVec 32) : (v &&& want) &&& 7 = (v &&& 7) &&& want := by
    rw [BitVec.and_assoc, BitVec.and_comm want, ← BitVec.and_assoc]
  unfold perm
  by_cases h : uid = caller
  · rw [ite_eq_left h, beq_iff_eq.mpr h]
    change mergeGPR 8 (if (((md >>> 6) &&& want) &&& 7 == want) then 1#8 else 0#8) 0 = _
    simp only [mask, beq_iff_eq]
    split <;> decide
  · rw [ite_eq_right h, beq_eq_false_iff_ne.mpr h]
    change mergeGPR 8 (if ((md &&& want) &&& 7 == want) then 1#8 else 0#8) 0 = _
    simp only [mask, beq_iff_eq]
    split <;> decide

theorem ramfs_perm (o : Ordinary r) (h : Entering r k root 0x203250 ret 1)
    (i : Slot) (arg : reg (stage r k) 7 = inodeAt i)
    (live : Resident (r.state k).cpu.external) :
    SyscallResult r k (k+14) root ret (reg (stage r k) 4)
      (perm (mode (r.state k).cpu.external i) (owner (r.state k).cpu.external i)
        (lo (stage r k) 6) (lo (stage r k) 2)) (StackPart (reg (stage r k) 4)) := by
  have loc := inodeAt_val i
  have bound := i.isLt
  have md := Pipes.small_add (a := inodeAt i) (i := 16) (by omega)
  have uid := Pipes.small_add (a := inodeAt i) (i := 20) (by omega)
  change (inodeAt i + 16).toNat = _ at md
  change (inodeAt i + 20).toNat = _ at uid
  have s0 := push o h.dest rfl h.stack.free.fst 0x55 (by unfold PushOpcode; decide) b203250
  have front := pushFlow s0 (Nat.le_refl _)
  have s1 : Changed r (k+1) root 0x203254 5 (reg (stage r (k+1)) 4) :=
    mov64RRStep o s0.dest 0x48 0xe5 (by decide) rfl b203251
  have f2 := front.trans (.plain s1.still)
  have s2 : Changed r (k+2) root 0x203257 0
      (num (ramReadU32 (r.state (k+2)).cpu.external (inodeAt i + 16)).toNat) :=
    Dispatch.load32LowStep o s1.dest 0 (.base 7 (.d8 16)) (by decide) rfl rfl b203254
      (by change reg (stage r (k+2)) 7 + 16 = _; rw [s1.other 7 (by decide), s0.regs 7 (by decide), arg])
      ((live.flow f2).backed (by omega) (by omega))
  have eax : lo (stage r (k+3)) 0 = mode (r.state k).cpu.external i := by
    unfold lo mode
    rw [s2.val, num_word_eq_memLoad32, lo_of_setWidth64, stackLoad f2 _ _ (by omega)]
  have s3 : Changed r (k+3) root 0x203259 1 ((lo (stage r (k+3)) 0).setWidth 64) :=
    mov32RRStep o s2.dest 0xc1 rfl b203257
  have s4 := shrMode o s3.dest
  have f5 := f2.trans (.plain ((s2.still.trans s3.still).trans s4.still))
  have rdi : reg (stage r (k+5)) 7 = inodeAt i := by
    rw [s4.other 7 (by decide), s3.other 7 (by decide), s2.other 7 (by decide),
      s1.other 7 (by decide), s0.regs 7 (by decide), arg]
  obtain ⟨s5, cmp⟩ := cmpMemReg o s4.dest 6 (.base 7 (.d8 20)) (by decide) rfl rfl
    b20325c (a := inodeAt i + 20) (by change reg (stage r (k+5)) 7 + 20 = _; rw [rdi])
    ((live.flow f5).backed (by omega) (by omega))
  have ce : cc (stage r (k+6)) 5 =
      !(owner (r.state k).cpu.external i == lo (stage r k) 6) := by
    rw [cc, cmp, condHolds_5, cmpSpec_ZF, stackLoad f5 _ _ (by omega)]
    change (!(owner _ i == lo (stage r (k+5)) 6)) = _
    unfold lo
    rw [s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide),
      s1.other 6 (by decide), s0.regs 6 (by decide)]
  have s6 := cmovMode o s5.dest
  have s7 := andWant o s6.dest
  have s8 : Changed r (k+8) root 0x203267 1 ((lo (stage r (k+8)) 1 &&& 7).setWidth 64) :=
    and32Imm o s7.dest 0xe1 7 rfl rfl b203264
  have s9 : Changed r (k+9) root 0x203269 0 0 := xor32SelfStep o s8.dest 0xc0 rfl rfl b203267
  obtain ⟨s10, cmp10⟩ := cmpWant o s9.dest
  have s11 : Changed r (k+11) root 0x20326e 0 (mergeGPR 8
      (if cc (stage r (k+11)) 4 then 1#8 else 0#8) (reg (stage r (k+11)) 0)) :=
    setccStep o s10.dest 4 0xc0 rfl (by decide) _ rfl b20326b
  have dx : lo (stage r (k+7)) 2 = lo (stage r k) 2 := by
    unfold lo
    rw [s6.other 2 (by decide), s5.regs, s4.other 2 (by decide), s3.other 2 (by decide),
      s2.other 2 (by decide), s1.other 2 (by decide), s0.regs 2 (by decide)]
  have result : reg (stage r (k+12)) 0 =
      perm (mode (r.state k).cpu.external i) (owner (r.state k).cpu.external i)
        (lo (stage r k) 6) (lo (stage r k) 2) := by
    rw [s11.val, s10.regs, s9.val, cc, cmp10, condHolds_4, cmpSpec_ZF]
    unfold lo at dx eax ce ⊢
    rw [s9.other 1 (by decide), s8.val, lo_of_setWidth64, lo, s7.val, lo_of_setWidth64, lo,
      s6.val, lo_of_setWidth64, ce, lo, s5.regs 0, s4.other 0 (by decide), s3.other 0 (by decide),
      eax, lo, s5.regs 1, s4.val, lo_of_setWidth64, lo, s3.val, lo_of_setWidth64, lo, eax,
      lo, s9.other 2 (by decide), s8.other 2 (by decide), s7.other 2 (by decide), dx]
    exact permAlgebra _ _ _ _
  have st : Still r (k+1) (k+12) :=
    (((((((((s1.still.trans s2.still).trans s3.still).trans s4.still).trans s5.still).trans
      s6.still).trans s7.still).trans s8.still).trans s9.still).trans s10.still).trans s11.still
  have keep (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j5 : j ≠ 5) :
      reg (stage r (k+12)) j = reg (stage r (k+1)) j := by
    rw [s11.other j j0, s10.regs, s9.other j j0, s8.other j j1, s7.other j j1, s6.other j j1,
      s5.regs, s4.other j j1, s3.other j j1, s2.other j j0, s1.other j j5]
  have stk := (h.stack.push s0).still st (keep 4 (by decide) (by decide) (by decide))
  have s12 := pop o s11.dest rfl stk.words.first 0x5d (by unfold PopOpcode; decide) (by decide) b20326e
  have sp12 : reg (stage r (k+12)) 4 + 8 = reg (stage r k) 4 := by
    rw [keep 4 (by decide) (by decide) (by decide), s0.ptr, BitVec.sub_add_cancel]
  have s13 := leave o s12.dest s12.ptr (stk.words.rest.first.move s12.below) h.low b20326f
  refine ⟨s13.dest, s13.val.trans (by rw [sp12]), ?_, ?_,
    front.trans (.plain ((st.trans s12.still).trans s13.still))⟩
  · rw [s13.other 0 (by decide), s12.regs 0 (by decide) (by decide), result]
  · intro j hj j4
    rw [s13.other j j4]
    by_cases j5 : j = 5
    · subst j; exact s12.val
    have js : j ≠ 0 ∧ j ≠ 1 := by
      rw [callee_saved_mem] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [s12.regs j j5 j4, keep j js.1 js.2 j5, s0.regs j j4]

end Ramfs

namespace Ramfs
private theorem b2037a0 : Slice 0x2037a0 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b2037a1 : Slice 0x2037a1 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b2037a4 : Slice 0x2037a4 [0x89, 0xf0] := by constructor; decide; decide; kernel_rfl
private theorem b2037a6 : Slice 0x2037a6 [0x48, 0x69, 0xc0, 0x68, 0x20, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2037ad : Slice 0x2037ad [0x48, 0xc7, 0x07, 0x01, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2037b4 : Slice 0x2037b4 [0x48, 0x8b, 0x88, 0xe0, 0x2a, 0x22, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2037bb : Slice 0x2037bb [0x48, 0x89, 0x4f, 0x08] := by constructor; decide; decide; kernel_rfl
private theorem b2037bf : Slice 0x2037bf [0x8b, 0x88, 0xf0, 0x2a, 0x22, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2037c5 : Slice 0x2037c5 [0x89, 0x4f, 0x10] := by constructor; decide; decide; kernel_rfl
private theorem b2037c8 : Slice 0x2037c8 [0x8b, 0x90, 0xf4, 0x2a, 0x22, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2037ce : Slice 0x2037ce [0x89, 0x57, 0x14] := by constructor; decide; decide; kernel_rfl
private theorem b2037d1 : Slice 0x2037d1 [0x81, 0xe1, 0x00, 0xf0, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2037d7 : Slice 0x2037d7 [0x81, 0xf9, 0x00, 0x40, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2037dd : Slice 0x2037dd [0x75, 0x04] := by constructor; decide; decide; kernel_rfl
private theorem b2037df : Slice 0x2037df [0x31, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b2037e1 : Slice 0x2037e1 [0xeb, 0x07] := by constructor; decide; decide; kernel_rfl
private theorem b2037e3 : Slice 0x2037e3 [0x48, 0x8b, 0x80, 0xe8, 0x2a, 0x22, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2037ea : Slice 0x2037ea [0x48, 0x89, 0x47, 0x18] := by constructor; decide; decide; kernel_rfl
private theorem b2037ee : Slice 0x2037ee [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b2037ef : Slice 0x2037ef [0xc3] := by constructor; decide; decide; kernel_rfl
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Protected)
variable {r : KernelRun} {k l : Nat} {root sp ret a p q st : Word} {P : Word → Prop}

private theorem statStoreFlow {cpu : Cpu} {n : Nat} {v : BitVec n} (o : Ordinary r)
    (covered : r.Covered k) (h : @Store (binding r k) root (stage r k) cpu q p n v)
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

private theorem storeWithEffect {op : Cpu → X86Proofs.Effect} {pre : Cpu → Prop} {bs : List UInt8}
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
  obtain ⟨hreach, hregs, hflow, hafter⟩ := statStoreFlow o h.covered st hi mask
  have eff : EffectAt r k root t q a v := st.toWriteEdge
  have res : quietResult r k t := eff.processor o.booted
  have hfl : flags (stage r (k + 1)) = flags t := by rw [res.next o]; rfl
  exact ⟨hreach, hregs, hflow, hafter, t, hfl, e⟩

theorem stat_store32LowStep (o : Ordinary r) (h : Reached r k root p) (src : BitVec 3)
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
  obtain ⟨hreach, hregs, hflow, hafter, t, hfl, e⟩ := storeWithEffect o h (p + num (2 + am.tail.length))
    (lo (stage r k) (gprNumber 0 0 src)) wr
    (mov_m32_r32_low_effect_step_data p src am hv hx hb)
    (mov_m32_r32_low_effect_exact_data p src am hv hx hb)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM32R32LowEffect]) hi mask
  exact ⟨hreach, hregs, hfl.trans (e.agrees.agree .flags (by simp [movM32R32LowEffect]) rfl), hflow, hafter⟩

theorem stat_store64Imm32Step (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32)
    (part : Slice p (rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)))
    (eq : am.addr (stage r k) (p + num (7 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 8)
    (hi : a.toNat + 8 ≤ 0x1600000)
    (mask : ∀ j < 8, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root (p + num (7 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? = (memStore (r.state k).cpu.external a (imm.signExtend 64))[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p + num (7 + am.tail.length))) 8 := by
    rw [stage_ram]; exact wr
  obtain ⟨hreach, hregs, hflow, hafter, _⟩ := storeWithEffect o h (p + num (7 + am.tail.length))
    (imm.signExtend 64) wr
    (mov_m64_imm32_effect_step_data p rex hrex am hv hx hb imm)
    (mov_m64_imm32_effect_exact_data p rex hrex am hv hx hb imm)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM64Imm32Effect]) hi mask
  exact ⟨hreach, hregs, hflow, hafter⟩
theorem inode_imul_stride (p : Slot) :
    BitVec.ofInt 64 ((num p.val).toInt * ((0x2068#32).signExtend 64).toInt) = num (8296 * p.val) := by
  have hp := p.isLt
  have h1 : (num p.val).toInt = (p.val : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hn : (num p.val).toNat = p.val := by
      unfold num; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hn, ite_eq_left (by omega)]
  have h2 : ((0x2068#32).signExtend 64).toInt = 8296 := rfl
  rw [h1, h2]
  have hmul : (p.val : Int) * 8296 = ((8296 * p.val : Nat) : Int) := by omega
  rw [hmul, BitVec.ofInt_natCast]
  rfl

private theorem maskType (o : Ordinary r) (h : Reached r k root 0x2037d1) :
    Changed r k root 0x2037d7 1 ((lo (stage r k) 1 &&& 0xf000).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x2037d7
    (and_r32_imm32_effect_step 0x2037d1 0xe1 0xf000 rfl rfl)
    (and_r32_imm32_effect_exact 0x2037d1 0xe1 0xf000 rfl rfl)
    h.pc b2037d1 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

private theorem cmpType (o : Ordinary r) (h : Reached r k root 0x2037d7) :
    Retained r k root 0x2037dd ∧ flags (stage r (k+1)) =
      cmpSpec (lo (stage r k) 1) 0x4000 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_, edge, e⟩ := plain h 0x2037dd
    (cmp_r32_imm32_effect_step 0x2037d7 0xf9 0x4000 rfl rfl)
    (cmp_r32_imm32_effect_exact 0x2037d7 0xf9 0x4000 rfl rfl) h.pc b2037d7 rfl rfl
  refine ⟨Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result edge o).next o]
  exact exactFlags e.flags

def StatArea (st x : Word) := st.toNat ≤ x.toNat ∧ x.toNat < st.toNat+32
structure StatBuffer (m : Ram) (st sp : Word) : Prop where
  lo : 0x629300 ≤ st.toNat
  hi : st.toNat + 32 ≤ 0x1600000
  away : st.toNat + 32 ≤ 0x1200000 ∨ sp.toNat + 8 ≤ st.toNat
  live : ∀ x, StatArea st x → (m[x]?).isSome

def statSize (m : Ram) (i : Slot) : Word :=
  if mode m i &&& 0xf000 = 0x4000 then 0 else sizeWord m i

structure StatRecord (m m' : Ram) (st : Word) (i : Slot) : Prop where
  dev : memLoad m' st 64 = 1
  ino : memLoad m' (st+8) 64 = generation m i
  kind : memLoad m' (st+16) 32 = mode m i
  uid : memLoad m' (st+20) 32 = owner m i
  size : memLoad m' (st+24) 64 = statSize m i

theorem StatBuffer.write {n : Nat} (b : StatBuffer (r.state k).cpu.external st sp)
    (f : Flow r k l P) (lo : st.toNat ≤ a.toNat) (hi : a.toNat+n ≤ st.toNat+32) :
    Writable (r.state l).cpu.external a n := by
  have := b.lo
  have := b.hi
  refine ⟨⟨by omega,Nat.le_trans (by omega : a.toNat+n ≤ 0x1600000) (by decide),?_⟩,?_⟩
  · intro j hj
    have := Pipes.small_add (a := a) (i := j) (by omega)
    exact f.live _ (.inl (by omega)) (b.live _ ⟨by omega,by omega⟩)
  · intro j hj hit
    have bd : 0x1600000 ≤ c6iMetalLayout.pageTables.base.toNat := by decide
    have low := Nat.le_trans bd hit.1
    rw [Pipes.small_add (by omega)] at low
    omega

private theorem statRead {n : Nat} (b : StatBuffer (r.state k).cpu.external st sp)
    (f : Flow r k l (fun x => StackPart sp x ∨ StatArea st x))
    (hi : a.toNat+n/8 ≤ 0x629300) :
    memLoad (r.state l).cpu.external a n = memLoad (r.state k).cpu.external a n := by
  apply flowMemLoadEq f _ _ (by omega)
  intro j hj ex
  have := Pipes.small_add (a:=a) (i:=j) (by omega)
  have := b.lo
  rcases ex with ex|ex <;> have := ex.1 <;> omega

private theorem statStack {w : Word} {m : Ram} (b : StatBuffer m st sp)
    (f : Flow r k l (StatArea st)) (c : Contains (r.state k).cpu.external a w)
    (hi : a.toNat ≤ sp.toNat) : Contains (r.state l).cpu.external a w := by
  have := c.hi
  have := c.lo
  refine ⟨f.cell c.toCell, (flowMemLoadEq f a 64 (by omega) ?_).trans c.value⟩
  intro j hj hx
  have := Pipes.small_add (a:=a) (i:=j) (by omega)
  have := b.away
  unfold StatArea at hx
  omega

private theorem statAddr (i : Slot) (off : Nat) :
    num (8296*i.val) + num (0x222ae0+off) = inodeAt i + num off := by
  rw [inodeAt,num_add,num_add]; congr 1; omega

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l : Nat} {root sp ret a p q st : Word} {P : Word → Prop}

private theorem pickSize (o : Ordinary r) (h : Reached r k root 0x2037d1)
    (i : Slot) (live : Resident (r.state k).cpu.external)
    (idx : reg (stage r k) 0 = num (8296*i.val)) :
    ∃ l, Reached r l root 0x2037ea ∧ Still r k l ∧
      (∀ j, j ≠ 0 → j ≠ 1 → reg (stage r l) j = reg (stage r k) j) ∧
      reg (stage r l) 0 = if lo (stage r k) 1 &&& 0xf000 = 0x4000 then 0 else
        sizeWord (r.state k).cpu.external i := by
  have a := maskType o h
  obtain ⟨b,fl⟩ := cmpType o a.dest
  have flag : cc (stage r (k+2)) 5 = !(lo (stage r k) 1 &&& 0xf000 == 0x4000) := by
    rw [cc,fl,condHolds_5,cmpSpec_ZF,lo,a.val,lo_of_setWidth64]
  have c := cond8 o b.dest 5 4 _ flag b2037dd (by decide)
  have pre := (a.still.trans b.still).trans c.still
  have reg0 (j : BitVec 5) (jne : j ≠ 1) :
      reg (stage r (k+3)) j = reg (stage r k) j := by rw [c.regs,b.regs,a.other j jne]
  by_cases test : lo (stage r k) 1 &&& 0xf000 = 0x4000
  · rw [test] at c
    simp only [ite_eq_left test]
    have d : Changed r (k+3) root 0x2037e1 0 0 :=
      xor32SelfStep o c.dest 0xc0 rfl rfl b2037df
    have e := jump8 o d.dest 7 b2037e1 (by decide)
    exact ⟨k+5,e.dest,(pre.trans d.still).trans e.still,
      fun j j0 j1 => (e.regs j).trans ((d.other j j0).trans (reg0 j j1)), (e.regs 0).trans d.val⟩
  · simp only [ite_eq_right test]
    rw [show (lo (stage r k) 1 &&& 0xf000 == 0x4000) = false by simpa using test] at c
    have loc := inodeAt_val i
    have := i.isLt
    have sz : (inodeAt i+8).toNat = (inodeAt i).toNat+8 :=
      Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
    have d : Changed r (k+3) root 0x2037ea 0 (sizeWord (r.state (k+3)).cpu.external i) :=
      Dispatch.load64Step o c.dest 0x48 (by decide) 0 (.base 0 (.d32 0x222ae8)) (by decide)
        rfl rfl b2037e3 (a:=inodeAt i+8)
        (by change reg (stage r (k+3)) 0 + num (0x222ae0+8) = _; rw [reg0 0 (by decide),idx,statAddr]; rfl)
        ((live.flow (P:=StackPart 0) (.plain pre)).backed (by omega) (by omega))
    exact ⟨k+4,d.dest,pre.trans d.still,fun j j0 j1 => (d.other j j0).trans (reg0 j j1),
      d.val.trans (stillMemLoadEq pre _ 64 (by omega))⟩

private theorem statKeep {bits : Nat} {v : BitVec bits} {m m' : Ram}
    (eff : ∀ x : Word, x.toNat < 0x1600000 → m'[x]? = (memStore m p v)[x]?)
    (a : Word) (n : Nat) (hi : p.toNat + bits/8 ≤ 0x1600000)
    (lo : a.toNat+n/8 ≤ p.toNat) : memLoad m' a n = memLoad m a n :=
  memLoad_after_store_disjoint n eff (by omega) hi (.inl lo)

theorem statSpan {n : Nat}
    (lo : st.toNat ≤ p.toNat) (hi : p.toNat+n ≤ st.toNat+32)
    (bound : st.toNat+32 ≤ 0x1600000) :
    ∀ j < n, StatArea st (p + BitVec.ofNat 64 j) := by
  intro j hj
  have := Pipes.small_add (a:=p) (i:=j) (by omega)
  exact ⟨by omega,by omega⟩

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k : Nat} {root ret st : Word}

theorem fill_stat_inode (o : Ordinary r) (h : Entering r k root 0x2037a0 ret 1)
    (i : Slot) (arg : lo (stage r k) 6 = BitVec.ofNat 32 i.val)
    (ptr : reg (stage r k) 7 = st) (live : Resident (r.state k).cpu.external)
    (b : StatBuffer (r.state k).cpu.external st (reg (stage r k) 4)) :
    ∃ l, SyscallResult r k l root ret (reg (stage r k) 4) (statSize (r.state k).cpu.external i)
      (fun x => StackPart (reg (stage r k) 4) x ∨ StatArea st x) ∧
      StatRecord (r.state k).cpu.external (r.state l).cpu.external st i := by
  have hi := b.hi
  have loc := inodeAt_val i
  have ib := i.isLt
  have z8 : (st+8).toNat = st.toNat+8 := Pipes.small_add (a:=st) (i:=8) (by omega)
  have z16 : (st+16).toNat = st.toNat+16 := Pipes.small_add (a:=st) (i:=16) (by omega)
  have z20 : (st+20).toNat = st.toNat+20 := Pipes.small_add (a:=st) (i:=20) (by omega)
  have z24 : (st+24).toNat = st.toNat+24 := Pipes.small_add (a:=st) (i:=24) (by omega)
  have i8 : (inodeAt i+8).toNat = (inodeAt i).toNat+8 := Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
  have i16 : (inodeAt i+16).toNat = (inodeAt i).toNat+16 := Pipes.small_add (a:=inodeAt i) (i:=16) (by omega)
  have i20 : (inodeAt i+20).toNat = (inodeAt i).toNat+20 := Pipes.small_add (a:=inodeAt i) (i:=20) (by omega)
  have a0 := push o h.dest rfl h.stack.free.fst 0x55 (by unfold PushOpcode; decide) b2037a0
  have front := pushFlow a0 (Nat.le_refl _)
  have a1 : Changed r (k+1) root 0x2037a4 5 (reg (stage r (k+1)) 4) :=
    mov64RRStep o a0.dest 0x48 0xe5 (by decide) rfl b2037a1
  have a2 : Changed r (k+2) root 0x2037a6 0 ((lo (stage r (k+2)) 6).setWidth 64) :=
    mov32RRStep o a1.dest 0xf0 rfl b2037a4
  have a3 : Changed r (k+3) root 0x2037ad 0
      (BitVec.ofInt 64 ((reg (stage r (k+3)) 0).toInt * ((0x2068#32).signExtend 64).toInt)) :=
    imul64Imm32Step o a2.dest 0x48 0xc0 (by decide) rfl 0x2068 b2037a6
  have idx : reg (stage r (k+4)) 0 = num (8296*i.val) := by
    unfold lo at arg
    rw [a3.val,a2.val,lo,a1.other 6 (by decide),a0.regs 6 (by decide),arg,
      ofNat32_setWidth64 (by omega),inode_imul_stride]
  have di : reg (stage r (k+4)) 7 = st := by
    rw [a3.other 7 (by decide),a2.other 7 (by decide),a1.other 7 (by decide),a0.regs 7 (by decide),ptr]
  have f4 : Flow r (k+1) (k+4) (StatArea st) :=
    .plain ((a1.still.trans a2.still).trans a3.still)
  obtain ⟨a4,r4,f4',w4⟩ := stat_store64Imm32Step o a3.dest 0x48 (by decide)
    (.base 7 .none) (by decide) rfl rfl 1 b2037ad (a:=st) (P:=StatArea st)
    (by change reg (stage r (k+4)) 7 + 0 = _; rw [di]; simp)
    (b.write (front.join f4) (by omega) (by omega)) (by omega) (statSpan (by omega) (by omega) hi)
  have f5 := f4.trans f4'
  have a5 : Changed r (k+5) root 0x2037bb 1 (generation (r.state (k+5)).cpu.external i) :=
    Dispatch.load64Step o a4 0x48 (by decide) 1 (.base 0 (.d32 0x222ae0)) (by decide)
      rfl rfl b2037b4 (a:=inodeAt i)
      (by change reg (stage r (k+5)) 0 + num (0x222ae0+0) = _
          rw [r4,idx,statAddr]; exact BitVec.add_zero _)
      ((live.flow (front.join f5)).backed (by omega) (by omega))
  have f6 := f5.trans (.plain a5.still)
  obtain ⟨a6,w6,_,_,r6,g6⟩ := Trap.store64Step o a5.dest 0x48 (by decide)
    (.base 7 (.d8 8)) (by decide) rfl rfl 1 b2037bb (dst:=st+8)
    (by change reg (stage r (k+6)) 7 + 8 = _; rw [a5.other 7 (by decide),r4,di])
    (b.write (front.join f6) (by omega) (by omega)) (by omega)
  have f7 := f6.trans (g6.allow fun x hx => by unfold StatArea; omega)
  have a7 : Changed r (k+7) root 0x2037c5 1
      (num (ramReadU32 (r.state (k+7)).cpu.external (inodeAt i+16)).toNat) :=
    Dispatch.load32LowStep o a6 1 (.base 0 (.d32 0x222af0)) (by decide) rfl rfl b2037bf
      (by change reg (stage r (k+7)) 0 + num (0x222ae0+16) = _
          rw [r6,a5.other 0 (by decide),r4,idx,statAddr]; rfl)
      ((live.flow (front.join f7)).backed (by omega) (by omega))
  have md : lo (stage r (k+8)) 1 = mode (r.state k).cpu.external i := by
    unfold lo mode
    rw [a7.val,num_word_eq_memLoad32,lo_of_setWidth64,statRead b (front.join f7) (by omega)]
  have f8 := f7.trans (.plain a7.still)
  have di8 : reg (stage r (k+8)) 7 = st := by
    rw [a7.other 7 (by decide),r6,a5.other 7 (by decide),r4,di]
  obtain ⟨a8,r8,_,g8,w8⟩ := stat_store32LowStep o a7.dest 1
    (.base 7 (.d8 16)) (by decide) rfl rfl b2037c5 (a:=st+16) (P:=StatArea st)
    (by change reg (stage r (k+8)) 7 + 16 = _; rw [di8])
    (b.write (front.join f8) (by omega) (by omega)) (by omega) (statSpan (by omega) (by omega) hi)
  have f9 := f8.trans g8
  have idx9 : reg (stage r (k+9)) 0 = num (8296*i.val) := by
    rw [r8,a7.other 0 (by decide),r6,a5.other 0 (by decide),r4,idx]
  have a9 : Changed r (k+9) root 0x2037ce 2
      (num (ramReadU32 (r.state (k+9)).cpu.external (inodeAt i+20)).toNat) :=
    Dispatch.load32LowStep o a8 2 (.base 0 (.d32 0x222af4)) (by decide) rfl rfl b2037c8
      (by change reg (stage r (k+9)) 0 + num (0x222ae0+20) = _
          rw [idx9,statAddr]; rfl)
      ((live.flow (front.join f9)).backed (by omega) (by omega))
  have uid : lo (stage r (k+10)) 2 = owner (r.state k).cpu.external i := by
    unfold lo owner
    rw [a9.val,num_word_eq_memLoad32,lo_of_setWidth64,statRead b (front.join f9) (by omega)]
  have f10 := f9.trans (.plain a9.still)
  obtain ⟨a10,r10,_,g10,w10⟩ := stat_store32LowStep o a9.dest 2
    (.base 7 (.d8 20)) (by decide) rfl rfl b2037ce (a:=st+20) (P:=StatArea st)
    (by change reg (stage r (k+10)) 7 + 20 = _; rw [a9.other 7 (by decide),r8,di8])
    (b.write (front.join f10) (by omega) (by omega)) (by omega) (statSpan (by omega) (by omega) hi)
  have f11 := f10.trans g10
  obtain ⟨l,last,step,kept,sz⟩ := pickSize o a10 i (live.flow (front.join f11))
    (by rw [r10,a9.other 0 (by decide),idx9])
  have size : reg (stage r l) 0 = statSize (r.state k).cpu.external i := by
    unfold lo at md
    rw [sz,lo,r10,a9.other 1 (by decide),r8,md,sizeWord,statRead b (front.join f11) (by omega)]
    rfl
  have fl := f11.trans (.plain step)
  obtain ⟨a12,w12,_,_,r12,g12⟩ := Trap.store64Step o last 0x48 (by decide)
    (.base 7 (.d8 24)) (by decide) rfl rfl 0 b2037ea (dst:=st+24)
    (by change reg (stage r l) 7 + 24 = _
        rw [kept 7 (by decide) (by decide),r10,a9.other 7 (by decide),r8,di8])
    (b.write (front.join fl) (by omega) (by omega)) (by omega)
  have body := fl.trans (g12.allow fun x hx => by unfold StatArea; omega)
  have saved (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j2 : j ≠ 2) (j5 : j ≠ 5) :
      reg (stage r (l+1)) j = reg (stage r (k+1)) j := by
    rw [r12,kept j j0 j1,r10,a9.other j j2,r8,a7.other j j1,r6,a5.other j j1,r4,
      a3.other j j0,a2.other j j0,a1.other j j5]
  have sp := (saved 4 (by decide) (by decide) (by decide) (by decide)).trans a0.ptr
  have ws := (h.stack.push a0).words
  rw [a0.ptr] at ws
  have pop0 := pop o a12 sp (statStack b body ws.first (by have := sub8Bound a0.entry; omega))
    0x5d (by unfold PopOpcode; decide) (by decide) b2037ee
  have rr := ws.rest.first
  rw [BitVec.sub_add_cancel] at rr
  have pop1 := leave o pop0.dest (pop0.ptr.trans (BitVec.sub_add_cancel _ _))
    ((statStack b body rr (Nat.le_refl _)).move pop0.below) h.low b2037ef
  have ep := pop0.still.trans pop1.still
  refine ⟨l+3,⟨pop1.dest,pop1.val,?_,?_,(front.join body).trans (.plain ep)⟩,?_⟩
  · rw [pop1.other 0 (by decide),pop0.regs 0 (by decide) (by decide),r12]; exact size
  · intro j cj j4
    rw [pop1.other j j4]
    by_cases j5 : j = 5
    · subst j; exact pop0.val
    have js : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by
      rw [callee_saved_mem] at cj
      rcases cj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [pop0.regs j j5 j4,saved j js.1 js.2.1 js.2.2 j5,a0.regs j j4]
  · change ∀ x : Word, x.toNat < 0x1600000 → _ =
      (memStore _ (st+24) (reg (stage r l) 0))[x]? at w12
    change ∀ x : Word, x.toNat < 0x1600000 → _ =
      (memStore _ (st+20) (lo (stage r (k+10)) 2))[x]? at w10
    change ∀ x : Word, x.toNat < 0x1600000 → _ =
      (memStore _ (st+16) (lo (stage r (k+8)) 1))[x]? at w8
    change ∀ x : Word, x.toNat < 0x1600000 → _ =
      (memStore _ (st+8) (reg (stage r (k+6)) 1))[x]? at w6
    constructor
    · rw [stillMemLoadEq ep _ _ (by omega),
          statKeep w12 _ _ (by omega) (by omega),
          stillMemLoadEq step _ _ (by omega),
          statKeep w10 _ _ (by omega) (by omega),
          stillMemLoadEq a9.still _ _ (by omega),
          statKeep w8 _ _ (by omega) (by omega),
          stillMemLoadEq a7.still _ _ (by omega),
          statKeep w6 _ _ (by omega) (by omega),
          stillMemLoadEq a5.still _ _ (by omega),
          memLoad_after_store_self w4 (by omega) (by decide) (by decide)]
      rfl
    · rw [stillMemLoadEq ep _ _ (by omega),
          statKeep w12 _ _ (by omega) (by omega),
          stillMemLoadEq step _ _ (by omega),
          statKeep w10 _ _ (by omega) (by omega),
          stillMemLoadEq a9.still _ _ (by omega),
          statKeep w8 _ _ (by omega) (by omega),
          stillMemLoadEq a7.still _ _ (by omega),
          memLoad_after_store_self w6 (by omega) (by decide) (by decide)]
      exact a5.val.trans (statRead b (front.join f5) (by omega))
    · rw [stillMemLoadEq ep _ _ (by omega),
          statKeep w12 _ _ (by omega) (by omega),
          stillMemLoadEq step _ _ (by omega),
          statKeep w10 _ _ (by omega) (by omega),
          stillMemLoadEq a9.still _ _ (by omega),
          memLoad_after_store_self w8 (by omega) (by decide) (by decide)]
      exact md
    · rw [stillMemLoadEq ep _ _ (by omega),
          statKeep w12 _ _ (by omega) (by omega),
          stillMemLoadEq step _ _ (by omega),
          memLoad_after_store_self w10 (by omega) (by decide) (by decide)]
      exact uid
    · rw [stillMemLoadEq ep _ _ (by omega),
          memLoad_after_store_self w12 (by omega) (by decide) (by decide)]
      exact size
end Ramfs

namespace Ramfs
private theorem b204900 : Slice 0x204900 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b204901 : Slice 0x204901 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b204904 : Slice 0x204904 [0xb1, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b204906 : Slice 0x204906 [0xba, 0x01, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20490b : Slice 0x20490b [0xb8, 0x64, 0x4b, 0x22, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b204910 : Slice 0x204910 [0xeb, 0x2e] := by constructor; decide; decide; kernel_rfl
private theorem b204920 : Slice 0x204920 [0x48, 0x81, 0xfa, 0xff, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b204927 : Slice 0x204927 [0x48, 0x8d, 0x72, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b20492b : Slice 0x20492b [0x0f, 0x92, 0xc1] := by constructor; decide; decide; kernel_rfl
private theorem b20492e : Slice 0x20492e [0x48, 0x05, 0x68, 0x20, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b204934 : Slice 0x204934 [0x48, 0x89, 0xf2] := by constructor; decide; decide; kernel_rfl
private theorem b204937 : Slice 0x204937 [0x48, 0x81, 0xfe, 0x00, 0x01, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20493e : Slice 0x20493e [0x74, 0x11] := by constructor; decide; decide; kernel_rfl
private theorem b204940 : Slice 0x204940 [0x48, 0x83, 0x78, 0xe4, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b204945 : Slice 0x204945 [0x74, 0xd9] := by constructor; decide; decide; kernel_rfl
private theorem b204947 : Slice 0x204947 [0x83, 0x38, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20494a : Slice 0x20494a [0x74, 0xd4] := by constructor; decide; decide; kernel_rfl
private theorem b20494c : Slice 0x20494c [0x39, 0x78, 0xfc] := by constructor; decide; decide; kernel_rfl
private theorem b20494f : Slice 0x20494f [0x75, 0xcf] := by constructor; decide; decide; kernel_rfl
private theorem b204951 : Slice 0x204951 [0x0f, 0xb6, 0xc1] := by constructor; decide; decide; kernel_rfl
private theorem b204954 : Slice 0x204954 [0x83, 0xe0, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b204957 : Slice 0x204957 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b204958 : Slice 0x204958 [0xc3] := by constructor; decide; decide; kernel_rfl

variable {r : KernelRun} {k l t : Nat} {root sp ret p : Word} {i : Slot}

private theorem clOne (o : Ordinary r) (h : Reached r k root 0x204904) :
    Changed r k root 0x204906 1 (mergeGPR 8 1 (reg (stage r k) 1)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x204906
    (mov_r8_imm8_effect_step 0x204904 0xb1 (by decide) 1)
    (mov_r8_imm8_effect_exact 0x204904 0xb1 (by decide) 1) h.pc b204904 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem dirLea (o : Ordinary r) (h : Reached r k root 0x204927) :
    Changed r k root 0x20492b 6 (reg (stage r k) 2 + 1) ∧
    flags (stage r (k+1)) = flags (stage r k) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20492b
    (lea_r64_effect_step 0x204927 0x48 (by decide) 6 (.base 2 (.d8 1)) (by decide) rfl rfl)
    (lea_r64_effect_exact 0x204927 0x48 (by decide) 6 (.base 2 (.d8 1)) (by decide) rfl rfl) h.pc b204927 rfl rfl
  refine ⟨?_,?_⟩
  · exact Fetched.change step o e.writes fun j ne =>
      e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]
    exact e.agrees.agree .flags (by change _ ∉ [Component.reg 6,.rip]; simp) rfl

private theorem dirInc (o : Ordinary r) (h : Reached r k root 0x20492e) :
    Changed r k root 0x204934 0 (reg (stage r k) 0 + 8296) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x204934
    (add_rax_imm32_effect_step 0x20492e 0x48 8296 (by decide))
    (add_rax_imm32_effect_exact 0x20492e 0x48 8296 (by decide)) h.pc b20492e rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

private theorem clOut (o : Ordinary r) (h : Reached r k root 0x204951) :
    Changed r k root 0x204954 0 (((reg (stage r k) 1).setWidth 8).setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x204954
    (movzx_r32_r8_effect_step 0x204951 0xc1 rfl (by decide))
    (movzx_r32_r8_effect_exact 0x204951 0xc1 rfl (by decide)) h.pc b204951 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

def isChild (m : Ram) (dir : BitVec 32) (i : Slot) : Prop :=
  generation m i ≠ 0 ∧ links m i ≠ 0 ∧ parent m i = dir

def hasChild (m : Ram) (dir : BitVec 32) (first : Nat) : Prop :=
  ∃ i : Slot, first ≤ i.val ∧ isChild m dir i

private structure Visit (r : KernelRun) (l t : Nat) (root : Word) (hit : Prop) : Prop where
  step : Still r l t
  keep : ∀ j, reg (stage r t) j = reg (stage r l) j
  found : hit → Reached r t root 0x204951
  miss : ¬ hit → Reached r t root 0x204920

private theorem dirVisit (o : Ordinary r) (h : Reached r l root 0x204940)
    (f : Flow r k l (StackPart sp)) (live : Resident (r.state k).cpu.external)
    (idx : reg (stage r l) 0 = inodeAt i + 28) :
    ∃ t, Visit r l t root (isChild (r.state k).cpu.external (lo (stage r l) 7) i) := by
  have loc := inodeAt_val i
  have ib := i.isLt
  have ln : (inodeAt i+28).toNat = (inodeAt i).toNat+28 := Pipes.small_add (a:=inodeAt i) (i:=28) (by omega)
  have pa : (inodeAt i+24).toNat = (inodeAt i).toNat+24 := Pipes.small_add (a:=inodeAt i) (i:=24) (by omega)
  obtain ⟨a,fa⟩ := Dispatch.cmpMem64Step o h 0x48 (by decide) (.base 0 (.d8 0xe4))
    (by decide) rfl rfl 0 b204940 (a:=inodeAt i)
    (by change reg (stage r l) 0 + (0xe4#8).signExtend 64 = _
        rw [idx,BitVec.add_assoc,show (28 : Word)+(0xe4#8).signExtend 64 = 0 by decide]; simp)
    ((live.flow f).backed (by omega) (by omega))
  have az : cc (stage r (l+1)) 4 = (generation (r.state k).cpu.external i == 0) := by
    rw [cc,fa,condHolds_4,cmpSpec_ZF,stackLoad f _ _ (by omega)]; rfl
  have b := cond8 o a.dest 4 0xd9 _ az b204945 (by decide)
  have two := a.still.trans b.still
  have k2 := fun j => (b.regs j).trans (a.regs j)
  by_cases dead : generation (r.state k).cpu.external i = 0
  · rw [dead] at b
    exact ⟨l+2,two,k2,fun ch => False.elim (ch.1 dead),fun _ => b.dest⟩
  rw [beq_eq_false_iff_ne.mpr dead] at b
  have f2 := f.trans (.plain two)
  obtain ⟨c,fc⟩ := cmpMem32LowStep o b.dest (.base 0 .none) (by decide) rfl rfl 0 b204947
    (a:=inodeAt i+28) (by change reg (stage r (l+2)) 0 + 0 = _; rw [k2,idx]; simp)
    ((live.flow f2).backed (by omega) (by omega))
  have cz : cc (stage r (l+3)) 4 = (links (r.state k).cpu.external i == 0) := by
    rw [cc,fc,condHolds_4,cmpSpec_ZF,stackLoad f2 _ _ (by omega)]; rfl
  have d := cond8 o c.dest 4 0xd4 _ cz b20494a (by decide)
  have four := (two.trans c.still).trans d.still
  have k4 := fun j => (d.regs j).trans ((c.regs j).trans (k2 j))
  by_cases gone : links (r.state k).cpu.external i = 0
  · rw [gone] at d
    exact ⟨l+4,four,k4,fun ch => False.elim (ch.2.1 gone),fun _ => d.dest⟩
  rw [beq_eq_false_iff_ne.mpr gone] at d
  have f4 := f.trans (.plain four)
  obtain ⟨e,fe⟩ := cmpMemReg o d.dest 7 (.base 0 (.d8 0xfc)) (by decide) rfl rfl b20494c
    (a:=inodeAt i+24) (by change reg (stage r (l+4)) 0 + (0xfc#8).signExtend 64 = _;
                           rw [k4,idx,BitVec.add_assoc]; rfl)
    ((live.flow f4).backed (by omega) (by omega))
  have ez : cc (stage r (l+5)) 5 = !(parent (r.state k).cpu.external i == lo (stage r l) 7) := by
    rw [cc,fe,condHolds_5,cmpSpec_ZF,stackLoad f4 _ _ (by omega),lo,k4]; rfl
  have jmp := cond8 o e.dest 5 0xcf _ ez b20494f (by decide)
  refine ⟨l+6,(four.trans e.still).trans jmp.still,
    fun j => (jmp.regs j).trans ((e.regs j).trans (k4 j)),?_,?_⟩
  · intro ch
    rw [beq_iff_eq.mpr ch.2.2] at jmp
    exact jmp.dest
  · intro no
    rw [beq_eq_false_iff_ne.mpr (fun eq => no ⟨dead,gone,eq⟩)] at jmp
    exact jmp.dest

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t : Nat} {root sp ret p : Word} {i : Slot}

private def DirKeeps (r : KernelRun) (l t : Nat) : Prop :=
  ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 6 → reg (stage r t) j = reg (stage r l) j

private structure Next (r : KernelRun) (l : Nat) (root : Word) (i : Slot) : Prop where
  step : Still r l (l+7)
  keep : DirKeeps r l (l+7)
  last : i.val = 255 → Reached r (l+7) root 0x204951 ∧ (reg (stage r (l+7)) 1).setWidth 8 = 0
  again : i.val < 255 → Reached r (l+7) root 0x204940 ∧ (reg (stage r (l+7)) 1).setWidth 8 = 1
  value : reg (stage r (l+7)) 2 = num (i.val+1)
  ptr : reg (stage r (l+7)) 0 = num (0x222ae0 + 8296*(i.val+1)) + 28

private theorem dirNext (o : Ordinary r) (h : Reached r l root 0x204920)
    (idx : reg (stage r l) 0 = inodeAt i + 28) (val : reg (stage r l) 2 = num i.val) :
    Next r l root i := by
  have ib := i.isLt
  obtain ⟨a,fa⟩ := cmp64Imm32Step o h 0x48 0xfa 255 (by decide) rfl rfl b204920
  obtain ⟨b,fb⟩ := dirLea o a.dest
  have less : cc (stage r (l+2)) 2 = decide (i.val < 255) := by
    rw [cc,fb,fa,condHolds_2]
    change decide ((reg (stage r l) 2).toNat < 255) = _
    rw [val,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have c : Changed r (l+2) root 0x20492e 1
      (mergeGPR 8 (if decide (i.val < 255) then 1#8 else 0#8) (reg (stage r (l+2)) 1)) :=
    setccStep o b.dest 2 0xc1 rfl (by decide) _ less b20492b
  have d := dirInc o c.dest
  have e : Changed r (l+4) root 0x204937 2 (reg (stage r (l+4)) 6) :=
    mov64RRStep o d.dest 0x48 0xf2 (by decide) rfl b204934
  obtain ⟨f,ff⟩ := cmp64Imm32Step o e.dest 0x48 0xfe 256 (by decide) rfl rfl b204937
  have six : reg (stage r (l+4)) 6 = num (i.val+1) := by
    rw [d.other 6 (by decide),c.other 6 (by decide),b.val,a.regs,val]
    exact num_add i.val 1
  have done : cc (stage r (l+6)) 4 = decide (i.val = 255) := by
    rw [cc,ff,condHolds_4,cmpSpec_ZF]
    change (reg (stage r (l+5)) 6 == num 256) = _
    rw [e.other 6 (by decide),six,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
    constructor
    · intro eq
      have := congrArg BitVec.toNat eq
      simp only [num,BitVec.toNat_ofNat] at this
      omega
    · intro eq; rw [eq]
  have g := cond8 o f.dest 4 0x11 _ done b20493e (by decide)
  have bit : (reg (stage r (l+7)) 1).setWidth 8 =
      (if decide (i.val < 255) then 1#8 else 0#8) := by
    rw [g.regs,f.regs,e.other 1 (by decide),d.other 1 (by decide),c.val,setWidth_mergeGPR8]
  refine ⟨(((((a.still.trans b.still).trans c.still).trans d.still).trans e.still).trans f.still).trans
    g.still,?_,?_,?_,?_,?_⟩
  · intro j j0 j1 j2 j6
    rw [g.regs,f.regs,e.other j j2,d.other j j0,c.other j j1,b.other j j6,a.regs]
  · intro eq
    rw [decide_eq_true eq] at g
    exact ⟨g.dest,by rw [bit,decide_eq_false (by omega)]; rfl⟩
  · intro lt
    rw [decide_eq_false (by omega)] at g
    exact ⟨g.dest,by rw [bit,decide_eq_true lt]; rfl⟩
  · rw [g.regs,f.regs,e.val,six]
  · rw [g.regs,f.regs,e.other 0 (by decide),d.val,c.other 0 (by decide),b.other 0 (by decide),
      a.regs,idx,inodeAt]
    change num _ + num 28 + num 8296 = num _ + num 28
    rw [num_add,num_add,num_add]; exact congrArg num (by omega)

private structure Scanned (r : KernelRun) (l t : Nat) (root : Word) (yes : Prop) : Prop where
  step : Still r l t
  keep : DirKeeps r l t
  dest : Reached r t root 0x204951
  found : yes → (reg (stage r t) 1).setWidth 8 = 1
  missing : ¬yes → (reg (stage r t) 1).setWidth 8 = 0

private theorem dirScan (o : Ordinary r) (live : Resident (r.state k).cpu.external)
    (budget : Nat) (enough : 256 ≤ i.val+budget) (h : Reached r l root 0x204940)
    (f : Flow r k l (StackPart sp)) (idx : reg (stage r l) 0 = inodeAt i + 28)
    (val : reg (stage r l) 2 = num i.val) (bit : (reg (stage r l) 1).setWidth 8 = 1) :
    ∃ t, Scanned r l t root (hasChild (r.state k).cpu.external (lo (stage r l) 7) i.val) := by
  induction budget generalizing i l with
  | zero => have := i.isLt; omega
  | succ n ih =>
    obtain ⟨m,v⟩ := dirVisit o h f live idx
    by_cases hit : isChild (r.state k).cpu.external (lo (stage r l) 7) i
    · exact ⟨m,v.step,fun j _ _ _ _ => v.keep j,v.found hit,fun _ => by rw [v.keep,bit],
        fun hn => False.elim (hn ⟨i,Nat.le_refl _,hit⟩)⟩
    have nxt := dirNext o (v.miss hit) (i:=i) ((v.keep 0).trans idx) ((v.keep 2).trans val)
    have st := v.step.trans nxt.step
    have stay : DirKeeps r l (m+7) := fun j j0 j1 j2 j6 => (nxt.keep j j0 j1 j2 j6).trans (v.keep j)
    have more (ch : hasChild (r.state k).cpu.external (lo (stage r l) 7) i.val) :
        hasChild (r.state k).cpu.external (lo (stage r l) 7) (i.val+1) := by
      obtain ⟨j,ge,ok⟩ := ch
      have ne : i.val ≠ j.val := fun eq => hit (Fin.ext eq ▸ ok)
      exact ⟨j,by omega,ok⟩
    by_cases last : i.val = 255
    · refine ⟨m+7,st,stay,(nxt.last last).1,?_,fun _ => (nxt.last last).2⟩
      intro ch
      obtain ⟨j,ge,_⟩ := more ch
      have := j.isLt
      omega
    have lt : i.val < 255 := by have := i.isLt; omega
    let j : Slot := ⟨i.val+1,by omega⟩
    obtain ⟨t,res⟩ := ih (i:=j) (by change 256 ≤ i.val+1+n; omega)
      (nxt.again lt).1 (f.trans (.plain st)) nxt.ptr nxt.value (nxt.again lt).2
    have dir : lo (stage r (m+7)) 7 = lo (stage r l) 7 := by
      rw [lo,stay 7 (by decide) (by decide) (by decide) (by decide)]; rfl
    rw [dir] at res
    refine ⟨t,st.trans res.step,fun a a0 a1 a2 a6 => (res.keep a a0 a1 a2 a6).trans
      (stay a a0 a1 a2 a6),res.dest,fun ch => res.found (more ch),?_⟩
    intro none
    apply res.missing
    rintro ⟨u,ge,ok⟩
    exact none ⟨u,Nat.le_trans (Nat.le_succ _) ge,ok⟩

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k : Nat} {root ret : Word}

theorem dir_has_children (o : Ordinary r) (h : Entering r k root 0x204900 ret 1)
    (live : Resident (r.state k).cpu.external) :
    ∃ t value, SyscallResult r k t root ret (reg (stage r k) 4) value
      (StackPart (reg (stage r k) 4)) ∧
      (value = 1 ↔ hasChild (r.state k).cpu.external (lo (stage r k) 7) 1) ∧
      (value = 0 ↔ ¬ hasChild (r.state k).cpu.external (lo (stage r k) 7) 1) := by
  have a := push o h.dest rfl h.stack.free.fst 0x55 (by unfold PushOpcode; decide) b204900
  have b : Changed r (k+1) root 0x204904 5 (reg (stage r (k+1)) 4) :=
    mov64RRStep o a.dest 0x48 0xe5 (by decide) rfl b204901
  have c := clOne o b.dest
  have d : Changed r (k+3) root 0x20490b 2 1 :=
    mov32Imm32Step o c.dest 0xba (by unfold MovImmOpcode; decide) 1 b204906
  have e : Changed r (k+4) root 0x204910 0 0x224b64 :=
    mov32Imm32Step o d.dest 0xb8 (by unfold MovImmOpcode; decide) 0x224b64 b20490b
  have j := jump8 o e.dest 0x2e b204910 (by decide)
  have start := (((b.still.trans c.still).trans d.still).trans e.still).trans j.still
  have front := pushFlow a (Nat.le_refl _)
  obtain ⟨t,scan⟩ := dirScan (i:=⟨1,by decide⟩) o live 255 (by decide) j.dest (front.trans (.plain start))
    (by rw [j.regs,e.val]; rfl) (by rw [j.regs,e.other 2 (by decide),d.val]; rfl)
    (by rw [j.regs,e.other 1 (by decide),d.other 1 (by decide),c.val,setWidth_mergeGPR8])
  have eq7 : lo (stage r (k+6)) 7 = lo (stage r k) 7 := by
    unfold lo
    rw [j.regs,e.other 7 (by decide),d.other 7 (by decide),c.other 7 (by decide),b.other 7 (by decide),
      a.regs 7 (by decide)]
  rw [eq7] at scan
  have out := clOut o scan.dest
  have mask : Changed r (t+1) root 0x204957 0 ((lo (stage r (t+1)) 0 &&& 1).setWidth 64) :=
    and32Imm o out.dest 0xe0 1 rfl rfl b204954
  have keep (z : BitVec 5) (z0 : z ≠ 0) (z1 : z ≠ 1) (z2 : z ≠ 2) (z5 : z ≠ 5) (z6 : z ≠ 6) :
      reg (stage r (t+2)) z = reg (stage r (k+1)) z := by
    rw [mask.other z z0,out.other z z0,scan.keep z z0 z1 z2 z6,j.regs,e.other z z0,
      d.other z z2,c.other z z1,b.other z z5]
  have st := ((start.trans scan.step).trans out.still).trans mask.still
  have stk := (h.stack.push a).still st (keep 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  have pop0 := pop o mask.dest rfl stk.words.first 0x5d (by unfold PopOpcode; decide) (by decide) b204957
  have ptr : reg (stage r (t+2)) 4 + 8 = reg (stage r k) 4 := by
    rw [keep 4 (by decide) (by decide) (by decide) (by decide) (by decide),a.ptr,BitVec.sub_add_cancel]
  have pop1 := leave o pop0.dest pop0.ptr (stk.words.rest.first.move pop0.below) h.low b204958
  refine ⟨t+4,reg (stage r (t+2)) 0,⟨pop1.dest,pop1.val.trans (by rw [ptr]),?_,?_,
    front.trans (.plain ((st.trans pop0.still).trans pop1.still))⟩,?_⟩
  · rw [pop1.other 0 (by decide),pop0.regs 0 (by decide) (by decide)]
  · intro z cz z4
    rw [pop1.other z z4]
    by_cases z5 : z = 5
    · subst z; exact pop0.val
    have zs : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 6 := by
      rw [callee_saved_mem] at cz
      rcases cz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [pop0.regs z z5 z4,keep z zs.1 zs.2.1 zs.2.2.1 z5 zs.2.2.2,a.regs z z4]
  · rw [mask.val,lo,out.val]
    by_cases yes : hasChild (r.state k).cpu.external (lo (stage r k) 7) 1
    · rw [scan.found yes]
      simp; exact yes
    · rw [scan.missing yes]
      simp; exact yes

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t entry depth : Nat} {root ret sp p : Word}

inductive Routine where
  | rd
  | wr
  | alloc

def Routine.start : Routine → Word
  | .rd => 0x203380
  | .wr => 0x203470
  | .alloc => 0x203b60

def Routine.finish : Routine → Word
  | .rd => 0x203458
  | .wr => 0x203793
  | .alloc => 0x203c5f

def savedWords (r : KernelRun) (k : Nat) (ret : Word) : List Word :=
  let s := stage r k
  [reg s 3,reg s 12,reg s 13,reg s 14,reg s 15,reg s 5,ret]

structure Saved (r : KernelRun) (k : Nat) (root ret : Word) (op : Routine) (depth : Nat) : Prop where
  dest : Reached r (k+7) root (op.start+13)
  stack : Stack r (k+7) depth (savedWords r k ret)
  pos : reg (stage r (k+7)) 4 = reg (stage r k) 4 - 48
  frame : reg (stage r (k+7)) 5 = reg (stage r k) 4 - 8
  keep : ∀ j, j ≠ 4 → j ≠ 5 → reg (stage r (k+7)) j = reg (stage r k) j
  flow : Flow r k (k+7) (StackPart (reg (stage r k) 4))

theorem saveFrame (op : Routine) (o : Ordinary r)
    (a : Entering r k root op.start ret (depth+6)) : Saved r k root ret op depth := by

  have s0 := a.stack
  have h0 : Pushed r (k+0) root (op.start+1) (reg (stage r (k+0)) 4 - 8)
      (reg (stage r (k+0)) 5) :=
    push o a.dest rfl s0.free.fst 0x55
      (by unfold PushOpcode; decide) (by cases op <;> (constructor; decide; decide; kernel_rfl))
  have s1 := s0.push h0
  have h1 : Changed r (k+1) root (op.start+4) 5 (reg (stage r (k+1)) 4) := by
    have m := mov64RRStep o h0.dest 0x48 0xe5 (by decide) rfl
      (by cases op <;> (constructor; decide; decide; kernel_rfl))
    rw [BitVec.add_assoc] at m
    exact m
  have s2 := s1.still h1.still (h1.other 4 (by decide))
  have h2 : Pushed r (k+2) root (op.start+6) (reg (stage r (k+2)) 4 - 8)
      (reg (stage r (k+2)) 15) :=
    by
    have m := pushHi o h1.dest rfl s2.free.fst 0x57
      (by unfold PushOpcode; decide) (by cases op <;> (constructor; decide; decide; kernel_rfl))
    rw [BitVec.add_assoc] at m
    exact m
  have s3 := s2.push h2
  rw [h1.other 15 (by decide),
      h0.regs 15 (by decide)] at s3
  have h3 : Pushed r (k+3) root (op.start+8) (reg (stage r (k+3)) 4 - 8)
      (reg (stage r (k+3)) 14) :=
    by
    have m := pushHi o h2.dest rfl s3.free.fst 0x56
      (by unfold PushOpcode; decide) (by cases op <;> (constructor; decide; decide; kernel_rfl))
    rw [BitVec.add_assoc] at m
    exact m
  have s4 := s3.push h3
  rw [h2.regs 14 (by decide),
      h1.other 14 (by decide),
      h0.regs 14 (by decide)] at s4
  have h4 : Pushed r (k+4) root (op.start+10) (reg (stage r (k+4)) 4 - 8)
      (reg (stage r (k+4)) 13) :=
    by
    have m := pushHi o h3.dest rfl s4.free.fst 0x55
      (by unfold PushOpcode; decide) (by cases op <;> (constructor; decide; decide; kernel_rfl))
    rw [BitVec.add_assoc] at m
    exact m
  have s5 := s4.push h4
  rw [h3.regs 13 (by decide),
      h2.regs 13 (by decide),
      h1.other 13 (by decide),
      h0.regs 13 (by decide)] at s5
  have h5 : Pushed r (k+5) root (op.start+12) (reg (stage r (k+5)) 4 - 8)
      (reg (stage r (k+5)) 12) :=
    by
    have m := pushHi o h4.dest rfl s5.free.fst 0x54
      (by unfold PushOpcode; decide) (by cases op <;> (constructor; decide; decide; kernel_rfl))
    rw [BitVec.add_assoc] at m
    exact m
  have s6 := s5.push h5
  rw [h4.regs 12 (by decide),
      h3.regs 12 (by decide),
      h2.regs 12 (by decide),
      h1.other 12 (by decide),
      h0.regs 12 (by decide)] at s6
  have h6 : Pushed r (k+6) root (op.start+13) (reg (stage r (k+6)) 4 - 8)
      (reg (stage r (k+6)) 3) :=
    by
    have m := push o h5.dest rfl s6.free.fst 0x53
      (by unfold PushOpcode; decide) (by cases op <;> (constructor; decide; decide; kernel_rfl))
    rw [BitVec.add_assoc] at m
    exact m
  have s7 := s6.push h6
  rw [h5.regs 3 (by decide),
      h4.regs 3 (by decide),
      h3.regs 3 (by decide),
      h2.regs 3 (by decide),
      h1.other 3 (by decide),
      h0.regs 3 (by decide)] at s7
  have pos : reg (stage r (k+7)) 4 = reg (stage r k) 4 - 48 := by
    rw [h6.ptr,h5.ptr,h4.ptr,h3.ptr,h2.ptr,h1.other 4 (by decide),h0.ptr]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  refine ⟨h6.dest,s7,pos,?_,?_,?_⟩
  · rw [h6.regs 5 (by decide),h5.regs 5 (by decide),h4.regs 5 (by decide),h3.regs 5 (by decide),
      h2.regs 5 (by decide),h1.val,h0.ptr]; rfl
  · intro j j4 j5
    rw [h6.regs j j4,h5.regs j j4,h4.regs j j4,h3.regs j j4,h2.regs j j4,
      h1.other j j5,h0.regs j j4]; rfl
  · have t0 := pushFlow h0 (Nat.le_refl _)
    have l2 : (reg (stage r (k+2)) 4).toNat ≤ (reg (stage r k) 4).toNat := by
      rw [h1.other 4 (by decide),h0.ptr]; exact sub8_le h0.entry (Nat.le_refl _)
    have l3 : (reg (stage r (k+3)) 4).toNat ≤ (reg (stage r k) 4).toNat := by
      rw [h2.ptr]; exact sub8_le h2.entry l2
    have l4 : (reg (stage r (k+4)) 4).toNat ≤ (reg (stage r k) 4).toNat := by
      rw [h3.ptr]; exact sub8_le h3.entry l3
    have l5 : (reg (stage r (k+5)) 4).toNat ≤ (reg (stage r k) 4).toNat := by
      rw [h4.ptr]; exact sub8_le h4.entry l4
    have l6 : (reg (stage r (k+6)) 4).toNat ≤ (reg (stage r k) 4).toNat := by
      rw [h5.ptr]; exact sub8_le h5.entry l5
    exact (((((t0.trans (.plain h1.still)).trans (pushFlow h2 l2)).trans
      (pushFlow h3 l3)).trans (pushFlow h4 l4)).trans (pushFlow h5 l5)).trans (pushFlow h6 l6)

theorem restoreFrame (op : Routine) (o : Ordinary r) (h : Reached r k root op.finish)
    (pos : reg (stage r k) 4 = reg (stage r entry) 4 - 48)
    (cells : Words (r.state k).cpu.external (reg (stage r k) 4) (savedWords r entry ret))
    (low : ret.toNat < 2^32) :
    Unwound r entry k (k+7) root ret (reg (stage r k) 0) := by
  have w1 := cells
  unfold savedWords at w1

  have h1 : Popped r (k+0) root (op.finish+1) (reg (stage r k) 4) 3 (reg (stage r entry) 3) :=
    pop o h rfl w1.first 0x5b (by unfold PopOpcode; decide) (by decide)
      (by cases op <;> (constructor; decide; decide; kernel_rfl))
  have w2 := w1.shift h1.below
  have h2 : Popped r (k+1) root (op.finish+3) (reg (stage r k) 4+8) 12 (reg (stage r entry) 12) :=
    by
    have m := popHi o h1.dest h1.ptr w2.first 0x5c (by unfold PopOpcode; decide) (by decide)
      (by cases op <;> (constructor; decide; decide; kernel_rfl))
    rw [BitVec.add_assoc] at m
    exact m
  have w3 := w2.shift h2.below
  have h3 : Popped r (k+2) root (op.finish+5) (reg (stage r k) 4+8+8) 13 (reg (stage r entry) 13) :=
    by
    have m := popHi o h2.dest h2.ptr w3.first 0x5d (by unfold PopOpcode; decide) (by decide)
      (by cases op <;> (constructor; decide; decide; kernel_rfl))
    rw [BitVec.add_assoc] at m
    exact m
  have w4 := w3.shift h3.below
  have h4 : Popped r (k+3) root (op.finish+7) (reg (stage r k) 4+8+8+8) 14 (reg (stage r entry) 14) :=
    by
    have m := popHi o h3.dest h3.ptr w4.first 0x5e (by unfold PopOpcode; decide) (by decide)
      (by cases op <;> (constructor; decide; decide; kernel_rfl))
    rw [BitVec.add_assoc] at m
    exact m
  have w5 := w4.shift h4.below
  have h5 : Popped r (k+4) root (op.finish+9) (reg (stage r k) 4+8+8+8+8) 15 (reg (stage r entry) 15) :=
    by
    have m := popHi o h4.dest h4.ptr w5.first 0x5f (by unfold PopOpcode; decide) (by decide)
      (by cases op <;> (constructor; decide; decide; kernel_rfl))
    rw [BitVec.add_assoc] at m
    exact m
  have w6 := w5.shift h5.below
  have h6 : Popped r (k+5) root (op.finish+10) (reg (stage r k) 4+8+8+8+8+8) 5 (reg (stage r entry) 5) :=
    by
    have m := pop o h5.dest h5.ptr w6.first 0x5d (by unfold PopOpcode; decide) (by decide)
      (by cases op <;> (constructor; decide; decide; kernel_rfl))
    rw [BitVec.add_assoc] at m
    exact m
  have w7 := w6.shift h6.below
  have retStep := leave o h6.dest h6.ptr w7.first low
    (by cases op <;> (constructor; decide; decide; kernel_rfl))
  refine ⟨((((((h1.still.trans h2.still).trans h3.still).trans h4.still).trans h5.still).trans h6.still).trans retStep.still),retStep.dest,?_,?_,?_⟩
  · rw [retStep.val,pos]
    change reg (stage r entry) 4 - 48 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = _
    rw [BitVec.sub_eq_add_neg]
    simp only [BitVec.add_assoc]
    exact congrArg (reg (stage r entry) 4 + ·) (by decide)
  · rw [retStep.other 0 (by decide),
      h6.regs 0 (by decide) (by decide),
      h5.regs 0 (by decide) (by decide),
      h4.regs 0 (by decide) (by decide),
      h3.regs 0 (by decide) (by decide),
      h2.regs 0 (by decide) (by decide),
      h1.regs 0 (by decide) (by decide)]; rfl
  · intro j good ne
    have split : ∀ j : BitVec 5, callee j → j ≠ 4 →
        j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by decide +kernel
    rcases split j good ne with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [retStep.other 3 (by decide),
        h6.regs 3 (by decide) (by decide),
        h5.regs 3 (by decide) (by decide),
        h4.regs 3 (by decide) (by decide),
        h3.regs 3 (by decide) (by decide),
        h2.regs 3 (by decide) (by decide),
        h1.val]
    · rw [retStep.other 5 (by decide),
        h6.val]
    · rw [retStep.other 12 (by decide),
        h6.regs 12 (by decide) (by decide),
        h5.regs 12 (by decide) (by decide),
        h4.regs 12 (by decide) (by decide),
        h3.regs 12 (by decide) (by decide),
        h2.val]
    · rw [retStep.other 13 (by decide),
        h6.regs 13 (by decide) (by decide),
        h5.regs 13 (by decide) (by decide),
        h4.regs 13 (by decide) (by decide),
        h3.val]
    · rw [retStep.other 14 (by decide),
        h6.regs 14 (by decide) (by decide),
        h5.regs 14 (by decide) (by decide),
        h4.val]
    · rw [retStep.other 15 (by decide),
        h6.regs 15 (by decide) (by decide),
        h5.val]

theorem sub64RR (o : Ordinary r) (h : Reached r k root p) (rex modrm : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (hm : modrmMod modrm = 3)
    (part : Slice p [rex,0x29,modrm]) :
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    let src := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)
    Changed r k root (p+3) dst (reg (stage r k) dst - reg (stage r k) src) ∧
    flags (stage r (k+1)) = cmpSpec (reg (stage r k) dst) (reg (stage r k) src) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+3)
    (sub_r64_r64_effect_step p rex modrm hrex hm)
    (sub_r64_r64_effect_exact p rex modrm hrex hm) h.pc part rfl rfl
  refine ⟨Fetched.change step o e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.flags,.rip]; simp; exact ne) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

theorem subStack (o : Ordinary r) (h : Reached r k root p) (imm : BitVec 8)
    (part : Slice p (0x48 :: 0x83 :: 0xec :: immBytes 8 imm)) :
    Changed r k root (p+4) 4 (reg (stage r k) 4 - imm.signExtend 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+4)
    (sub_r64_imm8_effect_step p 0x48 0xec imm (by decide) rfl rfl)
    (sub_r64_imm8_effect_exact p 0x48 0xec imm (by decide) rfl rfl) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

theorem stackAbove (f : Flow r k l (StackPart sp)) :
    Pipes.Above (r.state l).cpu.external (r.state k).cpu.external sp :=
  fun x lo hi => f.frame x (.inl hi) (fun bad => Nat.not_lt_of_ge lo bad.2)

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t depth : Nat} {root ret sp p : Word} {op : Routine}

def Routine.locals : Routine → BitVec 8
  | .rd => 8
  | .wr => 72
  | .alloc => 24

def Routine.ep : Routine → Word
  | .rd => 0x203454
  | .wr => 0x20378f
  | .alloc => 0x203c5b

theorem Saved.bound (s : Saved r k root ret op depth) :
    (reg (stage r (k+7)) 4).toNat ≤ (reg (stage r k) 4).toNat := by
  have top := s.stack.words.first.hi
  have lo := s.stack.words.first.lo
  have eq := s.pos
  rw [eq,BitVec.toNat_sub] at top lo ⊢
  simp only [show (48 : Word).toNat = 48 from rfl] at top lo ⊢
  omega

theorem Saved.finish (s : Saved r k root ret op depth) (o : Ordinary r)
    (low : ret.toNat < 2^32) (dest : Reached r l root op.ep)
    (flow : Flow r (k+7) l (StackPart (reg (stage r (k+7)) 4)))
    (pos : reg (stage r l) 4 = reg (stage r (k+7)) 4 - op.locals.signExtend 64) :
    SyscallResult r k (l+8) root ret (reg (stage r k) 4) (reg (stage r l) 0)
      (StackPart (reg (stage r k) 4)) := by
  have a : Changed r l root op.finish 4 (reg (stage r l) 4 + op.locals.signExtend 64) := by
    have step := add64Imm8Step o dest 0x48 0xc4 op.locals (by decide) rfl rfl
      (by cases op <;> (constructor; decide; decide; kernel_rfl))
    rw [show op.ep+4 = op.finish by cases op <;> decide] at step
    exact step
  have ptr : reg (stage r (l+1)) 4 = reg (stage r (k+7)) 4 := by
    rw [a.val,pos,BitVec.sub_add_cancel]
  have body := flow.trans (.plain a.still)
  have done := restoreFrame op o a.dest (ptr.trans s.pos)
    (s.stack.words.survive ⟨stackAbove body,ptr⟩) low
  have full := s.flow.trans (body.allow (fun _ hx => ⟨hx.1,Nat.lt_of_lt_of_le hx.2 s.bound⟩))
  exact ⟨done.dest,done.ptr,done.answer.trans (a.other 0 (by decide)),done.saved,
    full.trans (.plain done.steps)⟩

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t : Nat} {root ret sp p a : Word} {i : Slot} {m : Ram}

def nextId (m : Ram) := memLoad m 0x4292e0 64

private theorem localStore (o : Ordinary r) (h : Reached r k root p)
    (src : BitVec 3) (d : BitVec 8) (part : Slice p (0x89 :: (AddrMode.base 5 (.d8 d)).modrm src :: (AddrMode.base 5 (.d8 d)).tail))
    (c : Cell (r.state k).cpu.external a) (top : a.toNat+8 ≤ sp.toNat)
    (n : Nat) (hn : n ≤ 4) (addr : reg (stage r k) 5 + d.signExtend 64 = a + num n) :
    Reached r (k+1) root (p+3) ∧ (∀ j, reg (stage r (k+1)) j = reg (stage r k) j) ∧
    Flow r k (k+1) (StackPart sp) ∧
    (∀ x : Word, x.toNat < 0x1600000 → (r.state (k+1)).cpu.external[x]? =
      (memStore (r.state k).cpu.external (a+num n) (lo (stage r k) (gprNumber 0 0 src)))[x]?) := by
  have lo := c.lo
  have hi := c.hi
  have plus : (a+num n).toNat = a.toNat+n := Pipes.small_add (by omega)
  have wr : Writable (r.state k).cpu.external (a+num n) 4 := by
    refine ⟨⟨by omega,Nat.le_trans (by omega : (a+num n).toNat+4 ≤ 0x1600000) (by decide),?_⟩,?_⟩
    · intro j hj
      change ((r.state k).cpu.external[a+num n+num j]?).isSome
      rw [BitVec.add_assoc,num_add]
      exact c.live _ (by omega)
    · intro j hj
      change ¬TableBytes c6iMetalLayout (a+num n+num j)
      rw [BitVec.add_assoc,num_add]
      exact c.writable.safe _ (by omega)
  obtain ⟨dest,regs,_,flow,after⟩ := stat_store32LowStep o h src (.base 5 (.d8 d))
    ((by decide +kernel : ∀ v : BitVec 8, (AddrMode.base 5 (.d8 v)).Valid) d) rfl rfl part addr wr (by omega) (P:=StackPart sp)
    (by intro j hj; have := Pipes.small_add (a:=a+num n) (i:=j) (by omega); exact ⟨by omega,by omega⟩)
  exact ⟨dest,regs,flow,after⟩

private theorem immHigh (o : Ordinary r) (h : Reached r k root p) (op : UInt8)
    (hop : MovImmOpcode op) (imm : BitVec 32)
    (part : Slice p (0x41 :: op :: immBytes 32 imm)) :
    Changed r k root (p+6) (gprNumber 0 1 (opcodeReg op)) (imm.setWidth 64) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+6)
    (mov_r32_imm32_rex_effect_step p 0x41 op (by decide) hop imm)
    (mov_r32_imm32_rex_effect_exact p 0x41 op (by decide) hop imm) h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.rip]; simp; exact ne) rfl

private theorem align2 (o : Ordinary r) (h : Reached r k root p) (part : Slice p [0x66,0x90]) :
    Retained r k root (p+2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+2) (nop_66_effect_step p) (nop_66_effect_exact p) h.pc part rfl rfl
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)

structure AllocArgs (r : KernelRun) (k l : Nat) (sp : Word) : Prop where
  mode : memLoad (r.state l).cpu.external (sp-8+num 0) 32 = lo (stage r k) 2
  uid : memLoad (r.state l).cpu.external (sp-8-8+num 4) 32 = lo (stage r k) 1
  parent : memLoad (r.state l).cpu.external (sp-8+num 4) 32 = lo (stage r k) 7

structure AllocStart (r : KernelRun) (k : Nat) (root ret : Word) : Prop where
  saved : Saved r k root ret .alloc 3
  dest : Reached r (k+18) root 0x203ba0
  flow : Flow r (k+7) (k+18) (StackPart (reg (stage r (k+7)) 4))
  ptr : reg (stage r (k+18)) 4 = reg (stage r (k+7)) 4 - 24
  bp : reg (stage r (k+18)) 5 = reg (stage r k) 4 - 8
  name : reg (stage r (k+18)) 12 = reg (stage r k) 6
  idx : reg (stage r (k+18)) 14 = 1
  addr : reg (stage r (k+18)) 15 = 0x224b70
  args : AllocArgs r k (k+18) (reg (stage r (k+7)) 4)

theorem inode_alloc_start (o : Ordinary r) (h : Entering r k root 0x203b60 ret 9)
    (live : Resident (r.state k).cpu.external) :
    if nextId (r.state k).cpu.external = 0xffffffffffffffff then
      SyscallResult r k (k+22) root ret (reg (stage r k) 4) 0xffffffffffffffe4 (StackPart (reg (stage r k) 4))
    else AllocStart r k root ret := by
  have s := saveFrame (depth:=3) .alloc o h
  have a : Changed r (k+7) root 0x203b71 4 (reg (stage r (k+7)) 4 - 24) :=
    subStack o s.dest 24 (by constructor; decide; decide; kernel_rfl)
  have f1 : Flow r (k+7) (k+8) (StackPart (reg (stage r (k+7)) 4)) := .plain a.still
  have c1 := s.stack.free.fst
  have c2 := s.stack.free.rest.fst
  have t1 := sub8Bound c1
  have t2 := sub8Bound c2
  have bp : reg (stage r (k+8)) 5 = reg (stage r k) 4 - 8 := (a.other 5 (by decide)).trans s.frame
  obtain ⟨b,rb,fb,wb⟩ := localStore o a.dest 1 0xcc (by constructor; decide; decide; kernel_rfl)
    (f1.cell c2) (sp:=reg (stage r (k+7)) 4) (by omega) 4 (by decide)
    (by rw [bp,s.pos]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        exact congrArg (reg (stage r k) 4 + ·) (by decide))
  have f2 := f1.trans fb
  obtain ⟨c,rc,fc,wc⟩ := localStore o b 2 0xd0 (by constructor; decide; decide; kernel_rfl)
    (f2.cell c1) t1 0 (by decide)
    (by rw [rb,bp,s.pos]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        exact congrArg (reg (stage r k) 4 + ·) (by decide))
  have f3 := f2.trans fc
  obtain ⟨d,rd,fd,wd⟩ := localStore o c 7 0xd4 (by constructor; decide; decide; kernel_rfl)
    (f3.cell c1) t1 4 (by decide)
    (by rw [rc,rb,bp,s.pos]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        exact congrArg (reg (stage r k) 4 + ·) (by decide))
  have e : Changed r (k+11) root 0x203b81 0 0xffffffffffffffe4 :=
    Trap.mov64Imm32Step o d 0x48 0xc0 (by decide) rfl rfl 0xffffffe4
      (by constructor; decide; decide; kernel_rfl)
  have f5 := (f3.trans fd).trans (.plain e.still)
  have full := s.flow.trans (f5.allow fun _ hx => ⟨hx.1,Nat.lt_of_lt_of_le hx.2 s.bound⟩)
  obtain ⟨f,ff⟩ := Dispatch.cmpMem64Step o e.dest 0x48 (by decide) (.rip 0x225757)
    (by decide) rfl rfl 0xff (by constructor; decide; decide; kernel_rfl) (a:=0x4292e0) rfl
    ((live.flow full).backed (by decide) (by decide))
  have z : cc (stage r (k+13)) 4 = (nextId (r.state k).cpu.external == 0xffffffffffffffff) := by
    rw [cc,ff,condHolds_4,cmpSpec_ZF,stackLoad full _ _ (by decide)]; rfl
  have g := cond32 o f.dest 4 0xcc _ z (by constructor; decide; decide; kernel_rfl) (by decide)
  have flow := f5.trans (.plain (f.still.trans g.still))
  have keep (j : BitVec 5) (j0 : j ≠ 0) :
      reg (stage r (k+14)) j = reg (stage r (k+8)) j := by rw [g.regs,f.regs,e.other j j0,rd,rc,rb]
  split
  · rename_i max
    rw [beq_iff_eq.mpr max] at g
    have result := s.finish o h.low g.dest flow ((keep 4 (by decide)).trans a.val)
    rw [g.regs,f.regs,e.val] at result
    exact result
  · rename_i ok
    rw [beq_eq_false_iff_ne.mpr ok] at g
    have u : Changed r (k+14) root 0x203b92 12 (reg (stage r (k+14)) 6) :=
      mov64RRStep o g.dest 0x49 0xf4 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
    have v : Changed r (k+15) root 0x203b98 14 1 :=
      immHigh o u.dest 0xbe (by unfold MovImmOpcode; decide) 1 (by constructor; decide; decide; kernel_rfl)
    have w : Changed r (k+16) root 0x203b9e 15 0x224b70 :=
      immHigh o v.dest 0xbf (by unfold MovImmOpcode; decide) 0x224b70
        (by constructor; decide; decide; kernel_rfl)
    have x := align2 o w.dest (by constructor; decide; decide; kernel_rfl)
    refine ⟨s,x.dest,flow.trans (.plain (((u.still.trans v.still).trans w.still).trans x.still)),?_,?_,?_,?_,?_,?_⟩
    · rw [x.regs,w.other 4 (by decide),v.other 4 (by decide),u.other 4 (by decide),keep 4 (by decide),a.val]
    · rw [x.regs,w.other 5 (by decide),v.other 5 (by decide),u.other 5 (by decide),keep 5 (by decide),bp]
    · rw [x.regs,w.other 12 (by decide),v.other 12 (by decide),u.val,keep 6 (by decide),a.other 6 (by decide),
        s.keep 6 (by decide) (by decide)]
    · rw [x.regs,w.other 14 (by decide),v.val]
    · rw [x.regs,w.val]

    · have past := (((((e.still.trans f.still).trans g.still).trans u.still).trans v.still).trans w.still).trans x.still
      have top := c1.hi
      have md : (reg (stage r (k+7)) 4-8+num 0).toNat =
          (reg (stage r (k+7)) 4-8).toNat+0 := Pipes.small_add (by omega)
      have uid : (reg (stage r (k+7)) 4-8-8+num 4).toNat =
          (reg (stage r (k+7)) 4-8-8).toNat+4 := Pipes.small_add (by omega)
      have par : (reg (stage r (k+7)) 4-8+num 4).toNat =
          (reg (stage r (k+7)) 4-8).toNat+4 := Pipes.small_add (by omega)
      have storedMode := memLoad_after_store_self wc (by omega) (by decide) (by decide)
      have storedUid := memLoad_after_store_self wb (by omega) (by decide) (by decide)
      have storedParent := memLoad_after_store_self wd (by omega) (by decide) (by decide)
      constructor
      · rw [stillMemLoadEq past _ _ (by omega),memLoad_after_store_disjoint 32 wd
          (by omega) (by omega) (.inl (by omega)),storedMode]
        change lo (stage r (k+9)) 2 = _
        rw [lo,rb,a.other 2 (by decide),s.keep 2 (by decide) (by decide)]; rfl
      · rw [stillMemLoadEq past _ _ (by omega),memLoad_after_store_disjoint 32 wd
          (by omega) (by omega) (.inl (by omega)),memLoad_after_store_disjoint 32 wc
          (by omega) (by omega) (.inl (by omega)),storedUid]
        change lo (stage r (k+8)) 1 = _
        rw [lo,a.other 1 (by decide),s.keep 1 (by decide) (by decide)]; rfl
      · rw [stillMemLoadEq past _ _ (by omega),storedParent]
        change lo (stage r (k+10)) 7 = _
        rw [lo,rc,rb,a.other 7 (by decide),s.keep 7 (by decide) (by decide)]; rfl

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t : Nat} {root ret sp p : Word} {i : Slot} {m : Ram}

private theorem nextName (o : Ordinary r) (h : Reached r l root 0x203c40) :
    Changed r l root 0x203c47 15 (reg (stage r l) 15 + 8296) := by
  letI := binding r l
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x203c47
    (add_r64_imm32_effect_step 0x203c40 0x49 0xc7 8296 (by decide) rfl rfl)
    (add_r64_imm32_effect_exact 0x203c40 0x49 0xc7 8296 (by decide) rfl rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

def fullTable (m : Ram) : Prop := ∀ u : Slot, 1 ≤ u.val → generation m u ≠ 0

structure FirstFree (m : Ram) (i : Slot) : Prop where
  nonzero : 1 ≤ i.val
  free : generation m i = 0
  earlier : ∀ u : Slot, 1 ≤ u.val → u.val < i.val → generation m u ≠ 0

structure AllocFound (r : KernelRun) (k l : Nat) (root ret : Word) (i : Slot) : Prop where
  first : FirstFree (r.state k).cpu.external i
  init : AllocStart r k root ret
  dest : Reached r l root 0x203bb7
  scan : Still r (k+18) l
  ptr : reg (stage r l) 4 = reg (stage r (k+7)) 4 - 24
  bp : reg (stage r l) 5 = reg (stage r k) 4 - 8
  name : reg (stage r l) 12 = reg (stage r k) 6
  idx : reg (stage r l) 14 = num i.val
  addr : reg (stage r l) 15 = inodeAt i + 40
  stride : reg (stage r l) 3 = num (8296*i.val)
  zero : reg (stage r l) 13 = 0

private structure AllocCursor (r : KernelRun) (k l : Nat) (root : Word) (i : Slot) : Prop where
  dest : Reached r l root 0x203ba0
  scan : Still r (k+18) l
  ptr : reg (stage r l) 4 = reg (stage r (k+7)) 4 - 24
  bp : reg (stage r l) 5 = reg (stage r k) 4 - 8
  name : reg (stage r l) 12 = reg (stage r k) 6
  idx : reg (stage r l) 14 = num i.val
  addr : reg (stage r l) 15 = inodeAt i + 40
  pos : 1 ≤ i.val
  earlier : ∀ u : Slot, 1 ≤ u.val → u.val < i.val → generation (r.state k).cpu.external u ≠ 0

def AllocOutcome (r : KernelRun) (k : Nat) (root ret : Word) : Prop :=
  (fullTable (r.state k).cpu.external ∧
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) 0xffffffffffffffe4
      (StackPart (reg (stage r k) 4))) ∨
  ∃ i l, AllocFound r k l root ret i

private theorem allocScan (o : Ordinary r) (low : ret.toNat < 2^32)
    (live : Resident (r.state k).cpu.external) (start : AllocStart r k root ret)
    (budget : Nat) (enough : 256 ≤ i.val+budget) (cur : AllocCursor r k l root i) :
    AllocOutcome r k root ret := by
  induction budget generalizing i l with
  | zero => have := i.isLt; omega
  | succ n ih =>
    have bound := i.isLt
    have a : Changed r l root 0x203ba7 3
        (BitVec.ofInt 64 ((reg (stage r l) 14).toInt * ((0x2068#32).signExtend 64).toInt)) :=
      imul64Imm32Step o cur.dest 0x49 0xde (by decide) rfl 8296
        (by constructor; decide; decide; kernel_rfl)
    have idx : reg (stage r (l+1)) 3 = num (8296*i.val) := by
      rw [a.val,cur.idx,inode_imul_stride]
    have full := start.saved.flow.trans (start.flow.allow fun _ hx =>
      ⟨hx.1,Nat.lt_of_lt_of_le hx.2 start.saved.bound⟩)
    have ram := full.trans (.plain (cur.scan.trans a.still))
    have loc := inodeAt_val i
    have b : Changed r (l+1) root 0x203bae 13 (generation (r.state (l+1)).cpu.external i) :=
      Dispatch.load64Step o a.dest 0x4c (by decide) 5 (.base 3 (.d32 0x222ae0)) (by decide)
        rfl rfl (by constructor; decide; decide; kernel_rfl) (a:=inodeAt i)
        (by change reg (stage r (l+1)) 3 + num 0x222ae0 = _
            rw [idx,inodeAt,num_add]; exact congrArg num (by omega))
        ((live.flow ram).backed (by omega) (by omega))
    have gen : reg (stage r (l+2)) 13 = generation (r.state k).cpu.external i :=
      b.val.trans (stackLoad ram _ _ (by omega))
    obtain ⟨c,cz,_⟩ := test64SelfStep o b.dest 0x4d 0xed (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
    have flag : cc (stage r (l+3)) 5 = !(decide (generation (r.state k).cpu.external i = 0)) := by
      change cc _ 4 = decide (reg (stage r (l+2)) 13 = 0) at cz
      rw [cc,condHolds_5,←condHolds_4,←cc,cz,gen]
    have d := cond32 o c.dest 5 0x81 _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
    have scan := (((cur.scan.trans a.still).trans b.still).trans c.still).trans d.still
    have keep (j : BitVec 5) (j3 : j ≠ 3) (j13 : j ≠ 13) :
        reg (stage r (l+4)) j = reg (stage r l) j := by rw [d.regs,c.regs,b.other j j13,a.other j j3]
    have value : reg (stage r (l+4)) 13 = generation (r.state k).cpu.external i := by
      rw [d.regs,c.regs,gen]
    by_cases free : generation (r.state k).cpu.external i = 0
    · rw [decide_eq_true free] at d
      exact .inr ⟨i,l+4,⟨cur.pos,free,cur.earlier⟩,start,d.dest,scan,
        (keep 4 (by decide) (by decide)).trans cur.ptr,(keep 5 (by decide) (by decide)).trans cur.bp,
        (keep 12 (by decide) (by decide)).trans cur.name,(keep 14 (by decide) (by decide)).trans cur.idx,
        (keep 15 (by decide) (by decide)).trans cur.addr,
        (d.regs 3).trans ((c.regs 3).trans ((b.other 3 (by decide)).trans idx)),value.trans free⟩
    rw [decide_eq_false free] at d
    obtain ⟨e,ez,_⟩ := test64SelfStep o d.dest 0x4d 0xed (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
    change cc _ 4 = decide (reg (stage r (l+4)) 13 = 0) at ez
    rw [value,decide_eq_false free] at ez
    have f := cond8 o e.dest 4 0x1e _ ez (by constructor; decide; decide; kernel_rfl) (by decide)
    have g : Changed r (l+6) root 0x203c40 14 (reg (stage r (l+6)) 14 + 1) :=
      inc64Step o f.dest 0x49 0xc6 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    have h := nextName o g.dest
    have inc : reg (stage r (l+8)) 14 = num (i.val+1) := by
      rw [h.other 14 (by decide),g.val,f.regs,e.regs,keep 14 (by decide) (by decide),cur.idx]
      exact num_add _ 1
    obtain ⟨u,uf⟩ := cmp64Imm32Step o h.dest 0x49 0xfe 256 (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
    have neq : cc (stage r (l+9)) 5 = decide (i.val < 255) := by
      rw [cc,uf,condHolds_5,cmpSpec_ZF]
      change (!(reg (stage r (l+8)) 14 == num 256)) = _
      rw [inc,Bool.eq_iff_iff,Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq]
      constructor
      · intro ne
        by_cases lt : i.val < 255
        · exact lt
        exact False.elim (ne (congrArg num (by omega)))
      · intro lt eq
        have := congrArg BitVec.toNat eq
        simp only [num,BitVec.toNat_ofNat] at this
        omega
    have v := cond32 o u.dest 5 0xffffff4c _ neq (by constructor; decide; decide; kernel_rfl) (by decide)
    have st := (((((scan.trans e.still).trans f.still).trans g.still).trans h.still).trans u.still).trans v.still
    have fin (j : BitVec 5) (j3 : j ≠ 3) (j13 : j ≠ 13) (j14 : j ≠ 14) (j15 : j ≠ 15) :
        reg (stage r (l+10)) j = reg (stage r l) j := by
      rw [v.regs,u.regs,h.other j j15,g.other j j14,f.regs,e.regs,keep j j3 j13]
    have fullTo (j : Slot) (pos : 1 ≤ j.val) (le : j.val < i.val+1) :
        generation (r.state k).cpu.external j ≠ 0 := by
      by_cases same : i.val = j.val
      · rw [← Fin.ext same]; exact free
      exact cur.earlier j pos (by omega)
    have ptr := (fin 4 (by decide) (by decide) (by decide) (by decide)).trans cur.ptr
    by_cases lt : i.val < 255
    · rw [decide_eq_true lt] at v
      let j : Slot := ⟨i.val+1,by omega⟩
      apply ih (i:=j) (l:=l+10) (by change 256 ≤ i.val+1+n; omega)
      refine ⟨v.dest,st,ptr,(fin 5 (by decide) (by decide) (by decide) (by decide)).trans cur.bp,
        (fin 12 (by decide) (by decide) (by decide) (by decide)).trans cur.name,?_,?_,Nat.succ_pos _,fullTo⟩
      · rw [v.regs,u.regs,inc]
      · rw [v.regs,u.regs,h.val,g.other 15 (by decide),f.regs,e.regs,keep 15 (by decide) (by decide),cur.addr]
        change num (0x222ae0 + 8296*i.val) + num 40 + num 8296 =
          num (0x222ae0 + 8296*(i.val+1)) + num 40
        rw [num_add,num_add,num_add]; exact congrArg num (by omega)
    rw [decide_eq_false lt] at v
    have w : Changed r (l+10) root 0x203c5b 0 0xffffffffffffffe4 :=
      Trap.mov64Imm32Step o v.dest 0x48 0xc0 (by decide) rfl rfl 0xffffffe4
        (by constructor; decide; decide; kernel_rfl)
    have result := start.saved.finish o low w.dest (start.flow.trans (.plain (st.trans w.still)))
      ((w.other 4 (by decide)).trans ptr)
    rw [w.val] at result
    exact .inl ⟨fun j pos => fullTo j pos (by have := j.isLt; omega),_,result⟩

theorem inode_alloc_select (o : Ordinary r) (h : Entering r k root 0x203b60 ret 9)
    (live : Resident (r.state k).cpu.external)
    (valid : nextId (r.state k).cpu.external ≠ 0xffffffffffffffff) :
    AllocOutcome r k root ret := by
  have start := inode_alloc_start o h live
  rw [ite_eq_right valid] at start
  exact allocScan o h.low live start 255 (i:=⟨1,by decide⟩) (l:=k+18) (by decide)
    ⟨start.dest,⟨Nat.le_refl _,fun _ _ _ => by omega,fun _ _ _ => by omega,.refl⟩,start.ptr,start.bp,start.name,start.idx,start.addr,by decide,
      fun j ge lt => by change j.val < 1 at lt; omega⟩

theorem inode_alloc_enospc (o : Ordinary r) (h : Entering r k root 0x203b60 ret 9)
    (live : Resident (r.state k).cpu.external)
    (bad : nextId (r.state k).cpu.external = 0xffffffffffffffff ∨ fullTable (r.state k).cpu.external) :
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) 0xffffffffffffffe4
      (StackPart (reg (stage r k) 4)) := by
  by_cases max : nextId (r.state k).cpu.external = 0xffffffffffffffff
  · have result := inode_alloc_start o h live
    rw [ite_eq_left max] at result
    exact ⟨_,result⟩
  rcases inode_alloc_select o h live max with ⟨_,res⟩|⟨i,l,res⟩
  · exact res
  exact False.elim ((bad.resolve_left max) i res.first.nonzero res.first.free)

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l : Nat} {root ret sp p a dst : Word} {P : Word → Prop}
private theorem wideStore8 (o : Ordinary r) (h : Reached r k root p) (rex : UInt8)
    (hrex : RexPrefix rex.toBitVec) (src : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (part : Slice p (rex :: 0x88 :: am.modrm src :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 1)
    (hi : a.toNat + 1 ≤ 0x1600000)
    (mask : ∀ j < 1, P (a + BitVec.ofNat 64 j)) :
    Reached r (k + 1) root (p + num (3 + am.tail.length)) ∧
    (∀ j, reg (stage r (k + 1)) j = reg (stage r k) j) ∧
    Flow r k (k + 1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 1)).cpu.external[x]? =
        (memStore (r.state k).cpu.external a
          ((reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)).setWidth 8))[x]?) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at wr hi mask ⊢
  have wr' : Writable (stage r k).external.ram (am.addr (stage r k) (p + num (3 + am.tail.length))) 1 := by
    rw [stage_ram]; exact wr
  obtain ⟨hreach, hregs, hflow, hafter, _⟩ := storeWithEffect o h (p + num (3 + am.tail.length))
    ((reg (stage r k) (gprNumber 0 (rexR rex.toBitVec) src)).setWidth 8) wr
    (mov_m8_r8_rex_effect_step_data p rex hrex src am hv hx hb)
    (mov_m8_r8_rex_effect_exact_data p rex hrex src am hv hx hb)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (fun j => by simp [movM8R8Effect]) hi mask
  exact ⟨hreach, hregs, hflow, hafter⟩

structure Clearable (m : Ram) (dst : Word) (n : Nat) : Prop where
  lo : 4096 ≤ dst.toNat
  hi : dst.toNat+n ≤ 0x1600000
  live : ∀ j < n, (m[dst+num j]?).isSome

theorem Clearable.flow {n : Nat} (a : Clearable (r.state k).cpu.external dst n) (f : Flow r k l P) :
    Clearable (r.state l).cpu.external dst n :=
  ⟨a.lo,a.hi,fun j hj => f.live _ (.inl (by
    have := a.hi
    rw [num,Pipes.small_add (by omega)]; omega)) (a.live j hj)⟩

private theorem Clearable.byte {n i : Nat} {m : Ram} (a : Clearable m dst n) (lt : i < n) :
    Writable m (dst+num i) 1 := by
  have := a.lo
  have := a.hi
  have loc : (dst+num i).toNat = dst.toNat+i := Pipes.small_add (by omega)
  refine ⟨⟨by omega,Nat.le_trans (by omega : (dst+num i).toNat+1 ≤ 0x1600000) (by decide),?_⟩,?_⟩
  · intro j hj
    rw [show j = 0 by omega,show BitVec.ofNat 64 0 = 0 from rfl]
    simpa using a.live i lt
  · intro j hj hit
    have bd : 0x1600000 ≤ c6iMetalLayout.pageTables.base.toNat := by decide
    have low := Nat.le_trans bd hit.1
    rw [Pipes.small_add (by omega)] at low
    omega

private def ClearRange (dst : Word) (i n : Nat) (x : Word) :=
  dst.toNat + i ≤ x.toNat ∧ x.toNat < dst.toNat+n

private structure Cleared (r : KernelRun) (k l : Nat) (root dst : Word) (i n : Nat) : Prop where
  dest : Reached r l root 0x206f0c
  keep : ∀ j, j ≠ 1 → reg (stage r l) j = reg (stage r k) j
  flow : Flow r k l (ClearRange dst i n)
  zero : ∀ j, i ≤ j → j < n → (r.state l).cpu.external[dst+num j]? = some 0

private theorem clearLoop {n i : Nat} (o : Ordinary r)
    (budget : Nat) (enough : n ≤ i+budget) (lt : i < n)
    (h : Reached r k root 0x206f00) (area : Clearable (r.state k).cpu.external dst n)
    (base : reg (stage r k) 0 = dst) (idx : reg (stage r k) 1 = num i)
    (count : reg (stage r k) 2 = num n) (zero : (reg (stage r k) 6).setWidth 8 = 0) :
    ∃ l, Cleared r k l root dst i n := by
  induction budget generalizing i k with
  | zero => omega
  | succ budget ih =>
    have hi := area.hi
    have loc : (dst+num i).toNat = dst.toNat+i := Pipes.small_add (by omega)
    obtain ⟨a,regs,storeFlow,after⟩ := wideStore8 o h 0x40 (by decide) 6
      (.sib 0 (some 1) 0 .none) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      (a:=dst+num i) (P:=ClearRange dst i n)
      (by change reg (stage r k) 0 + (reg (stage r k) 1 <<< 0) + 0 = _
          rw [base,idx]; simp)
      (area.byte lt) (by omega)
      (by intro j hj; have := Pipes.small_add (a:=dst+num i) (i:=j) (by omega); exact ⟨by omega,by omega⟩)
    have atByte : (r.state (k+1)).cpu.external[dst+num i]? = some 0 := by
      rw [after _ (by omega)]
      change (memStore _ _ ((reg (stage r k) 6).setWidth 8))[_]? = _
      rw [zero]
      have eq := memStore_getElem?_self (r.state k).cpu.external (dst+num i) (0#8)
        (by decide) 0 (by decide)
      rw [show BitVec.ofNat 64 0 = 0 from rfl] at eq
      rw [show storedByte (0#8) 0 = 0 by decide] at eq
      simpa using eq
    have b : Changed r (k+1) root 0x206f07 1 (reg (stage r (k+1)) 1+1) :=
      inc64Step o a 0x48 0xc1 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    have inc : reg (stage r (k+2)) 1 = num (i+1) := by
      rw [b.val,regs,idx]; exact num_add i 1
    obtain ⟨c,fl⟩ := cmp64RRStep o b.dest 0x48 0xca (by decide) rfl
      (by constructor; decide; decide; kernel_rfl)
    have more : cc (stage r (k+3)) 5 = decide (i+1 < n) := by
      rw [cc,fl,condHolds_5,cmpSpec_ZF]
      change (!(reg (stage r (k+2)) 2 == reg (stage r (k+2)) 1)) = _
      rw [b.other 2 (by decide),regs,count,inc,Bool.eq_iff_iff,Bool.not_eq_true',
        beq_eq_false_iff_ne,decide_eq_true_eq]
      constructor
      · intro ne; have diff : n ≠ i+1 := fun eq => ne (congrArg num eq); omega
      · intro small eq
        have := congrArg BitVec.toNat eq
        simp only [num,BitVec.toNat_ofNat] at this
        omega
    have d := cond8 o c.dest 5 0xf4 _ more (by constructor; decide; decide; kernel_rfl) (by decide)
    have st := (b.still.trans c.still).trans d.still
    have flow := storeFlow.trans (.plain st)
    have kept (j : BitVec 5) (j1 : j ≠ 1) : reg (stage r (k+4)) j = reg (stage r k) j := by
      rw [d.regs,c.regs,b.other j j1,regs]
    have head : (r.state (k+4)).cpu.external[dst+num i]? = some 0 :=
      (st.frame _ (by omega)).trans atByte
    by_cases next : i+1 < n
    · rw [decide_eq_true next] at d
      obtain ⟨l,res⟩ := ih (i:=i+1) (by omega) next d.dest (area.flow flow)
        ((kept 0 (by decide)).trans base) (by rw [d.regs,c.regs,inc])
        ((kept 2 (by decide)).trans count) (by rw [kept 6 (by decide),zero])
      refine ⟨l,res.dest,fun j j1 => (res.keep j j1).trans (kept j j1),
        flow.trans (res.flow.allow fun x hx => ⟨Nat.le_trans (by omega) hx.1,hx.2⟩),?_⟩
      intro j ge top
      by_cases same : i = j
      · subst j
        exact (res.flow.frame _ (.inl (by omega)) (fun bad => by have := bad.1; omega)).trans head
      exact res.zero j (by omega) top
    · rw [decide_eq_false next] at d
      exact ⟨k+4,d.dest,kept,flow,fun j ge top => by rw [show j=i by omega]; exact head⟩

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l n : Nat} {root ret sp a dst v : Word}

def SafeClear (sp dst : Word) (n : Nat) :=
  dst.toNat + n ≤ 0x1200000 ∨ sp.toNat+8 ≤ dst.toNat

private theorem afterClear (f : Flow r k l (RangeMask dst n))
    (c : Contains (r.state k).cpu.external a v) (bound : a.toNat ≤ sp.toNat)
    (away : SafeClear sp dst n) : Contains (r.state l).cpu.external a v := by
  have := c.hi
  have := c.lo
  refine ⟨f.cell c.toCell,(flowMemLoadEq f a 64 (by omega) ?_).trans c.value⟩
  intro j hj hx
  have := Pipes.small_add (a:=a) (i:=j) (by omega)
  unfold SafeClear at away
  unfold RangeMask at hx
  omega

theorem memset_zero (o : Ordinary r) (h : Entering r k root 0x206ef0 ret 1)
    (area : Clearable (r.state k).cpu.external dst n) (pos : 0 < n)
    (di : reg (stage r k) 7 = dst) (zero : (reg (stage r k) 6).setWidth 8 = 0)
    (count : reg (stage r k) 2 = num n) (safe : SafeClear (reg (stage r k) 4) dst n) :
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) dst
      (fun x => StackPart (reg (stage r k) 4) x ∨ RangeMask dst n x) ∧
      ∀ j < n, (r.state t).cpu.external[dst+num j]? = some 0 := by
  have a := push o h.dest rfl h.stack.free.fst 0x55 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have front := pushFlow a (Nat.le_refl _)
  have b : Changed r (k+1) root 0x206ef4 5 (reg (stage r (k+1)) 4) :=
    mov64RRStep o a.dest 0x48 0xe5 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (k+2) root 0x206ef7 0 (reg (stage r (k+2)) 7) :=
    mov64RRStep o b.dest 0x48 0xf8 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨d,z,_⟩ := test64SelfStep o c.dest 0x48 0xd2 (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
  have hi := area.hi
  have nz : num n ≠ 0 := by
    intro eq
    have eq' := congrArg BitVec.toNat eq
    rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at eq'
    exact Nat.ne_of_gt pos eq'
  change cc _ 4 = decide (reg (stage r (k+3)) 2 = 0) at z
  rw [c.other 2 (by decide),b.other 2 (by decide),a.regs 2 (by decide),count,decide_eq_false nz] at z
  have e := cond8 o d.dest 4 0x10 _ z (by constructor; decide; decide; kernel_rfl) (by decide)
  have f : Changed r (k+5) root 0x206efe 1 0 :=
    xor32SelfStep o e.dest 0xc9 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have g := align2 o f.dest (by constructor; decide; decide; kernel_rfl)
  have pre := ((((b.still.trans c.still).trans d.still).trans e.still).trans f.still).trans g.still
  have keep (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j5 : j ≠ 5) :
      reg (stage r (k+7)) j = reg (stage r (k+1)) j := by
    rw [g.regs,f.other j j1,e.regs,d.regs,c.other j j0,b.other j j5]
  have ax : reg (stage r (k+7)) 0 = dst := by
    rw [g.regs,f.other 0 (by decide),e.regs,d.regs,c.val,b.other 7 (by decide),a.regs 7 (by decide),di]
  obtain ⟨l,loop⟩ := clearLoop (i:=0) o n (by omega) pos g.dest
    (area.flow (front.trans (.plain pre))) ax (by rw [g.regs,f.val]; rfl)
    (by rw [keep 2 (by decide) (by decide) (by decide),a.regs 2 (by decide),count])
    (by rw [keep 6 (by decide) (by decide) (by decide),a.regs 6 (by decide),zero])
  have body : Flow r (k+1) l (RangeMask dst n) := (Flow.plain pre).trans loop.flow
  have ws := (h.stack.push a).words
  rw [a.ptr] at ws
  have ptr : reg (stage r l) 4 = reg (stage r k) 4-8 := by
    rw [loop.keep 4 (by decide),keep 4 (by decide) (by decide) (by decide),a.ptr]
  have pop0 := pop o loop.dest ptr (afterClear body ws.first (by have := sub8Bound a.entry; omega) safe)
    0x5d (by unfold PopOpcode; decide) (by decide) (by constructor; decide; decide; kernel_rfl)
  have rr := ws.rest.first
  rw [BitVec.sub_add_cancel] at rr
  have pop1 := leave o pop0.dest (pop0.ptr.trans (BitVec.sub_add_cancel _ _))
    ((afterClear body rr (Nat.le_refl _) safe).move pop0.below) h.low (by constructor; decide; decide; kernel_rfl)
  have ep := pop0.still.trans pop1.still
  refine ⟨l+2,⟨pop1.dest,pop1.val,?_,?_,(front.join body).trans (.plain ep)⟩,?_⟩
  · rw [pop1.other 0 (by decide),pop0.regs 0 (by decide) (by decide),loop.keep 0 (by decide),ax]
  · intro j cj j4
    rw [pop1.other j j4]
    by_cases j5 : j = 5
    · subst j; exact pop0.val
    have js : j ≠ 0 ∧ j ≠ 1 := by
      rw [callee_saved_mem] at cj
      rcases cj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [pop0.regs j j5 j4,loop.keep j js.2,keep j js.1 js.2 j5,a.regs j j4]
  · intro j hj
    have loc : (dst+num j).toNat = dst.toNat+j := Pipes.small_add (by omega)
    exact (ep.frame _ (by omega)).trans (loop.zero j (Nat.zero_le _) hj)

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t n : Nat} {root ret sp a : Word} {i : Slot} {m : Ram}

theorem Resident.writable (live : Resident m) (lo : 0x222ae0 ≤ a.toNat)
    (hi : a.toNat+n ≤ 0x629300) : Writable m a n := by
  refine ⟨live.backed lo hi,?_⟩
  intro j hj hit
  have low : 0x1a00000 ≤ (a+num j).toNat := hit.1
  have loc : (a+num j).toNat = a.toNat+j := Pipes.small_add (by omega)
  omega

def allocSp (r : KernelRun) (k : Nat) := reg (stage r (k+7)) 4
def allocLocal (r : KernelRun) (k : Nat) := allocSp r k-8-8-8
def slotRange (i : Slot) := RangeMask (inodeAt i) 8296
def allocFrame (sp : Word) (i : Slot) (x : Word) :=
  StackPart sp x ∨ slotRange i x ∨ RangeMask 0x4292e0 8 x

private theorem localEq (r : KernelRun) (k : Nat) :
    allocLocal r k = allocSp r k - 24 := by
  unfold allocLocal
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  exact congrArg (allocSp r k + ·) (by decide)

structure AllocCleared (r : KernelRun) (k l t : Nat) (root ret : Word) (i : Slot) : Prop where
  found : AllocFound r k l root ret i
  pc : Reached r t root 0x203bce
  kept : ∀ j, callee j → reg (stage r t) j = reg (stage r l) j
  flow : Flow r l t (fun x => StackPart (allocSp r k-8-8) x ∨ slotRange i x)
  address : Contains (r.state t).cpu.external (allocLocal r k) (inodeAt i)
  bytes : ∀ j < 8296, (r.state t).cpu.external[inodeAt i+num j]? = some 0

theorem AllocFound.before (s : AllocFound r k l root ret i) :
    Flow r k l (StackPart (reg (stage r k) 4)) :=
  s.init.saved.flow.trans ((s.init.flow.trans (.plain s.scan)).allow
    fun _ hx => ⟨hx.1,Nat.lt_of_lt_of_le hx.2 s.init.saved.bound⟩)

theorem inode_alloc_clear (o : Ordinary r) (s : AllocFound r k l root ret i)
    (live : Resident (r.state k).cpu.external)
    (space : Space (r.state k).cpu.external (reg (stage r k) 4) 11) :
    ∃ t, AllocCleared r k l t root ret i := by
  have loc := inodeAt_val i
  have ib := i.isLt
  have un : allocLocal r k = reg (stage r k) 4-8-8-8-8-8-8-8-8-8 := by
    rw [allocLocal,allocSp,s.init.saved.pos]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  have cell0 : Cell (r.state (k+7)).cpu.external (allocLocal r k) :=
    s.init.saved.stack.free.rest.rest.fst
  have hi := cell0.hi
  have lo := cell0.lo
  have bd : (allocLocal r k).toNat + 8 ≤ (allocSp r k-8-8).toNat := sub8Bound cell0
  have room : Space (r.state l).cpu.external (allocLocal r k) 2 := by
    rw [un]
    exact (flowSpace s.before space).rest.rest.rest.rest.rest.rest.rest.rest.rest
  have cell := (s.init.flow.trans (.plain s.scan)).cell cell0
  have a : Changed r l root 0x203bbe 7 (reg (stage r l) 3 + num 0x222ae0) :=
    lea64Step o s.dest 0x48 (by decide) 7 (.base 3 (.d32 0x222ae0)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have di : reg (stage r (l+1)) 7 = inodeAt i := by
    rw [a.val,s.stride,num_add,inodeAt,Nat.add_comm]
  obtain ⟨pc,after,_,_,regs,storeFlow⟩ := Trap.store64Step o a.dest 0x48 (by decide)
    (.base 5 (.d8 0xc0)) (by decide) rfl rfl 7 (by constructor; decide; decide; kernel_rfl) (dst:=allocLocal r k)
    (by change reg (stage r (l+1)) 5 + (0xc0#8).signExtend 64 = _
        rw [a.other 5 (by decide),s.bp,localEq,allocSp,s.init.saved.pos]
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        exact congrArg (reg (stage r k) 4 + ·) (by decide))
    (cell.transport a.still.frame).writable hi
  have c : Changed r (l+2) root 0x203bc7 2 (num 8296) :=
    mov32Imm32Step o pc 0xba (by unfold MovImmOpcode; decide) 8296 (by constructor; decide; decide; kernel_rfl)
  have e : Changed r (l+3) root 0x203bc9 6 0 := xor32SelfStep o c.dest 0xf6 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have st := c.still.trans e.still
  have pre : Flow r l (l+4) (StackPart (allocSp r k-8-8)) :=
    ((Flow.plain a.still).trans (storeFlow.allow (by
      intro x hx; exact ⟨Nat.le_trans lo hx.1,Nat.lt_of_lt_of_le hx.2 bd⟩))).trans (.plain st)
  have destWord : Contains (r.state (l+4)).cpu.external (allocLocal r k) (inodeAt i) :=
    ⟨pre.cell cell,(stillMemLoadEq st _ _ hi).trans
      ((memLoad_after_store_self after hi (by decide) (by decide)).trans di)⟩
  have reg4 : reg (stage r (l+4)) 4 = allocLocal r k := by
    rw [e.other 4 (by decide),c.other 4 (by decide),regs,a.other 4 (by decide),s.ptr,localEq,allocSp]
  have free := flowSpace pre room
  have push : Pushed r (l+4) root 0x206ef0 (allocLocal r k-8) 0x203bce :=
    call o e.dest (by rw [reg4]) free.fst 0x3322 (by constructor; decide; decide; kernel_rfl) (by decide)
  have top := sub8Bound free.fst
  have pushFl : Flow r (l+4) (l+5) (StackPart (allocLocal r k)) := .push push top
  have h : Entering r (l+5) root 0x206ef0 0x203bce 1 :=
    ⟨push.dest,.start (by rw [push.ptr]; exact free.rest.move (fun _ x => push.keep x))
      (by rw [push.ptr]; exact ⟨push.keep push.entry,push.top⟩),by decide⟩
  have mem := ((live.flow s.before).flow pre).flow pushFl
  have area : Clearable (r.state (l+5)).cpu.external (inodeAt i) 8296 :=
    ⟨by omega,by omega,(mem.backed (a:=inodeAt i) (n:=8296) (by omega) (by omega)).live⟩
  obtain ⟨t,back,bytes⟩ := memset_zero o h area (by decide)
    (by rw [push.regs 7 (by decide),e.other 7 (by decide),c.other 7 (by decide),regs,di])
    (by rw [push.regs 6 (by decide),e.val]; rfl)
    (by rw [push.regs 2 (by decide),e.other 2 (by decide),c.val]) (.inl (by omega))
  have post : Flow r (l+4) t (fun x => StackPart (allocLocal r k) x ∨ slotRange i x) := by
    refine (pushFl.allow fun _ hx => .inl hx).trans (back.flow.allow ?_)
    intro x hx
    rw [push.ptr] at hx
    exact hx.imp (fun v => ⟨v.1,by have := v.2; omega⟩) id
  refine ⟨t,s,back.dest,?_,(pre.allow fun _ hx => .inl hx).trans (post.allow ?_),
    flowContains post destWord ?_,bytes⟩
  · intro j hj
    by_cases eq : j = 4
    · rw [eq,back.rsp,push.ptr,BitVec.sub_add_cancel,localEq,allocSp,s.ptr]
    have ne : j ≠ 6 ∧ j ≠ 2 ∧ j ≠ 7 := by
      exact (by decide +kernel : ∀ j : BitVec 5, callee j → j ≠ 6 ∧ j ≠ 2 ∧ j ≠ 7) j hj
    rw [back.callee j hj eq,push.regs j eq,e.other j ne.1,c.other j ne.2.1,regs,a.other j ne.2.2]
  · intro x hx
    exact hx.imp (fun v => ⟨v.1,by have := v.2; omega⟩) id
  · intro j hj hx
    have := Pipes.small_add (a:=allocLocal r k) (i:=j) (by omega)
    unfold StackPart slotRange RangeMask at hx
    omega

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t u n : Nat} {root ret sp a : Word} {i : Slot}

def stampRange (i : Slot) (x : Word) :=
  RangeMask (inodeAt i) 8 x ∨ RangeMask 0x4292e0 8 x

structure Stamped (r : KernelRun) (k t u : Nat) (root : Word) (i : Slot) : Prop where
  pc : Reached r u root 0x203be6
  flow : Flow r t u (stampRange i)
  keep : ∀ j, callee j → reg (stage r u) j = reg (stage r t) j
  id : generation (r.state u).cpu.external i = nextId (r.state k).cpu.external
  next : nextId (r.state u).cpu.external = nextId (r.state k).cpu.external + 1

theorem AllocCleared.full (c : AllocCleared r k l t root ret i) :
    Flow r k t (fun x => StackPart (reg (stage r k) 4) x ∨ slotRange i x) := by
  have b1 : (allocSp r k-8).toNat+8 ≤ (allocSp r k).toNat :=
    sub8Bound c.found.init.saved.stack.free.fst
  have b2 : (allocSp r k-8-8).toNat+8 ≤ (allocSp r k-8).toNat :=
    sub8Bound c.found.init.saved.stack.free.rest.fst
  have bd : (allocSp r k).toNat ≤ (reg (stage r k) 4).toNat := c.found.init.saved.bound
  refine (c.found.before.allow fun _ hx => .inl hx).trans (c.flow.allow ?_)
  intro x hx
  exact hx.imp (fun v => ⟨v.1,by have := v.2; omega⟩) id

theorem inode_alloc_stamp (o : Ordinary r) (s : AllocCleared r k l t root ret i)
    (live : Resident (r.state k).cpu.external) : Stamped r k t (t+5) root i := by
  have loc := inodeAt_val i
  have ib := i.isLt
  have tot : (inodeAt i).toNat + 8296 ≤ 0x4292e0 := by omega
  have mem := live.flow s.full
  have a : Changed r t root 0x203bd5 0 (nextId (r.state t).cpu.external) :=
    Dispatch.load64Step o s.pc 0x48 (by decide) 0 (.rip 0x22570b) (by decide)
      rfl rfl (by constructor; decide; decide; kernel_rfl) (a:=0x4292e0) rfl (mem.backed (by decide) (by decide))
  have id : reg (stage r (t+1)) 0 = nextId (r.state k).cpu.external := by
    refine a.val.trans (flowMemLoadEq s.full 0x4292e0 64 (by decide) ?_)
    intro j hj hx
    have x := Pipes.small_add (a:=0x4292e0) (i:=j) (by change 0x4292e0+j < 0x1600000; omega)
    change _ = 0x4292e0+j at x
    unfold StackPart slotRange RangeMask at hx
    omega
  have rd := s.address.toCell.transport a.still.frame
  have b : Changed r (t+1) root 0x203bd9 1 (memLoad (r.state (t+1)).cpu.external (allocLocal r k) 64) :=
    Dispatch.load64Step o a.dest 0x48 (by decide) 1 (.base 5 (.d8 0xc0)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r (t+1)) 5 + (0xc0#8).signExtend 64 = _
          rw [a.other 5 (by decide),s.kept 5 (by decide),s.found.bp,localEq,allocSp,s.found.init.saved.pos]
          simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
          exact congrArg (reg (stage r k) 4 + ·) (by decide)) rd.writable.toBacked
  have addr : reg (stage r (t+2)) 1 = inodeAt i := by
    rw [b.val,stillMemLoadEq a.still _ _ rd.hi,s.address.value]
  have pre : Flow r t (t+2) (stampRange i) := .plain (a.still.trans b.still)
  obtain ⟨pc,regs,f,w⟩ := Dispatch.store64Step o b.dest 0x48 (by decide) 0 (.base 1 .none)
    (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl) (a:=inodeAt i) (P:=stampRange i)
    (by change reg (stage r (t+2)) 1+0 = _; rw [addr]; exact BitVec.add_zero _)
    ((mem.flow pre).writable (by omega) (by omega)) (by omega)
    (by intro j hj; have := Pipes.small_add (a:=inodeAt i) (i:=j) (by omega); exact .inl ⟨by omega,by omega⟩)
  have inc : Changed r (t+3) root 0x203bdf 0 (reg (stage r (t+3)) 0 + 1) :=
    inc64Step o pc 0x48 0xc0 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have prior := (pre.trans f).trans (.plain inc.still)
  obtain ⟨endAt,kept,flow,written⟩ := Dispatch.store64Step o inc.dest 0x48 (by decide) 0 (.rip 0x2256fa)
    (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl) (a:=0x4292e0) (P:=stampRange i) rfl
    ((mem.flow prior).writable (by decide) (by decide)) (by decide)
    (by intro j hj; have := Pipes.small_add (a:=0x4292e0) (i:=j) (by change 0x4292e0+j < 0x1600000; omega)
        exact .inr ⟨by omega,by omega⟩)
  have stored : generation (r.state (t+3)).cpu.external i = nextId (r.state k).cpu.external :=
    (memLoad_after_store_self w (by omega) (by decide) (by decide)).trans ((b.other 0 (by decide)).trans id)
  refine ⟨endAt,prior.trans flow,?_,?_,?_⟩
  · intro j hj
    have ne := (by decide +kernel : ∀ j : BitVec 5, callee j → j ≠ 0 ∧ j ≠ 1) j hj
    rw [kept,inc.other j ne.1,regs,b.other j ne.2,a.other j ne.1]
  · exact (memLoad_after_store_disjoint (a:=inodeAt i) 64 written (by omega) (by decide)
      (.inl (by change _ ≤ 0x4292e0; omega))).trans
        ((stillMemLoadEq inc.still _ _ (by omega)).trans stored)
  · refine (memLoad_after_store_self written (by decide) (by decide) (by decide)).trans ?_
    change reg (stage r (t+4)) 0 = _
    rw [inc.val,regs,b.other 0 (by decide),id]

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t u : Nat} {root ret sp p x y : Word} {i : Slot} {m : Ram}
  {P : Word → Prop} {v : BitVec 32}

structure Saved32 (m : Ram) (a : Word) (v : BitVec 32) : Prop where
  read : Backed m a 4
  lo : 0x1200000 ≤ a.toNat
  hi : a.toNat+4 ≤ 0x1600000
  val : memLoad m a 32 = v

private theorem saved32 {j : Nat} (cell : Cell m x) (le : j ≤ 4)
    (eq : memLoad m (x+num j) 32 = v) : Saved32 m (x+num j) v := by
  have := cell.hi
  have := cell.lo
  have loc : (x+num j).toNat = x.toNat+j := Pipes.small_add (by omega)
  refine ⟨⟨by omega,Nat.le_trans (by omega : (x+num j).toNat+4 ≤ 0x1600000) (by decide),?_⟩,
    by omega,by omega,eq⟩
  intro h hh
  change (m[x+num j+num h]?).isSome
  rw [BitVec.add_assoc,num_add]
  exact cell.live _ (by omega)

private theorem Saved32.move (a : Saved32 (r.state k).cpu.external x v)
    (f : Flow r k l P) (off : ∀ y : Word, x.toNat ≤ y.toNat → ¬P y) :
    Saved32 (r.state l).cpu.external x v := by
  have := a.hi
  refine ⟨⟨a.read.lo,a.read.hi,?_⟩,a.lo,a.hi,(flowMemLoadEq f x 32 a.hi ?_).trans a.val⟩
  · intro j hj
    exact f.live _ (.inl (by rw [Pipes.small_add (by omega)]; omega)) (a.read.live j hj)
  · intro j hj
    exact off _ (by rw [Pipes.small_add (by omega)]; omega)

private theorem fieldCopy (o : Ordinary r) (h : Reached r k root p)
    (a : Saved32 (r.state k).cpu.external x v)
    (mem : Resident (r.state k).cpu.external)
    (low : 0x222ae0 ≤ y.toNat) (top : y.toNat+4 ≤ 0x629300)
    (src : BitVec 8) (dst : BitVec 32)
    (ea : reg (stage r k) 5 + src.signExtend 64 = x)
    (eb : reg (stage r k) 3 + dst.signExtend 64 = y)
    (fetchCode : Slice p (0x8b :: (AddrMode.base 5 (.d8 src)).modrm 0 :: (AddrMode.base 5 (.d8 src)).tail))
    (storeCode : Slice (p+3) (0x89 :: (AddrMode.base 3 (.d32 dst)).modrm 0 :: (AddrMode.base 3 (.d32 dst)).tail)) :
    Reached r (k+2) root (p+9) ∧ (∀ j, j ≠ 0 → reg (stage r (k+2)) j = reg (stage r k) j) ∧
    Flow r k (k+2) (RangeMask y 4) ∧ memLoad (r.state (k+2)).cpu.external y 32 = v := by
  have b : Changed r k root (p+3) 0 (num (ramReadU32 (r.state k).cpu.external x).toNat) :=
    Dispatch.load32LowStep o h 0 (.base 5 (.d8 src))
      ((by decide +kernel : ∀ d : BitVec 8, (AddrMode.base 5 (.d8 d)).Valid) src)
      rfl rfl fetchCode ea a.read
  have pre : Flow r k (k+1) (RangeMask y 4) := .plain b.still
  obtain ⟨pc,regs,_,fl,after⟩ := store32LowStep o b.dest 0 (.base 3 (.d32 dst))
    (by simp [AddrMode.Valid]; decide) rfl rfl storeCode (a:=y) (P:=RangeMask y 4)
    (by change reg (stage r (k+1)) 3 + dst.signExtend 64 = _; rw [b.other 3 (by decide),eb])
    ((mem.flow pre).writable low top) (by omega)
    (by intro j hj; have := Pipes.small_add (a:=y) (i:=j) (by omega); exact ⟨by omega,by omega⟩)
  refine ⟨?_,fun j hj => (regs j).trans (b.other j hj),pre.trans fl,
    (memLoad_after_store_self after (by omega) (by decide) (by decide)).trans ?_⟩
  · rw [show p+9 = p+3+6 by rw [BitVec.add_assoc]; rfl]; exact pc
  · change lo (stage r (k+1)) 0 = _
    rw [lo,b.val,num_word_eq_memLoad32,lo_of_setWidth64,a.val]
end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t u j : Nat} {root ret x y : Word} {i : Slot}
  {P : Word → Prop} {v : BitVec 32}

private theorem Saved32.keepLow (h : Saved32 (r.state k).cpu.external x v)
    (f : Flow r k l (RangeMask y 4)) (bd : y.toNat+4 ≤ 0x1200000) :
    Saved32 (r.state l).cpu.external x v := by
  refine h.move f ?_
  intro a low hit
  have := h.lo
  have := hit.2
  omega

private theorem keep32 (f : Flow r k l (RangeMask y 4)) (le : x.toNat+4 ≤ y.toNat)
    (hi : y.toNat+4 ≤ 0x1600000) (old : memLoad (r.state k).cpu.external x 32 = v) :
    memLoad (r.state l).cpu.external x 32 = v := by
  refine (flowMemLoadEq f x 32 (by omega) ?_).trans old
  intro j hj hit
  have := Pipes.small_add (a:=x) (i:=j) (by omega)
  have := hit.1
  omega

private theorem AllocCleared.locals (s : AllocCleared r k l t root ret i) (id : Stamped r k t u root i) :
    Saved32 (r.state u).cpu.external (allocSp r k-8+num 0) (lo (stage r k) 2) ∧
    Saved32 (r.state u).cpu.external (allocSp r k-8-8+num 4) (lo (stage r k) 1) ∧
    Saved32 (r.state u).cpu.external (allocSp r k-8+num 4) (lo (stage r k) 7) := by
  have init := s.found.init
  have sec : Cell (r.state (k+18)).cpu.external (allocSp r k-8-8) :=
    init.flow.cell init.saved.stack.free.rest.fst
  have fst : Cell (r.state (k+18)).cpu.external (allocSp r k-8) :=
    init.flow.cell init.saved.stack.free.fst
  have a := saved32 (j:=0) fst (by decide) init.args.mode
  have b := saved32 (j:=4) sec (by decide) init.args.uid
  have c := saved32 (j:=4) fst (by decide) init.args.parent
  have w : Flow r (k+18) u (allocFrame (allocSp r k-8-8) i) := by
    refine (Flow.plain s.found.scan).trans ((s.flow.allow ?_).trans (id.flow.allow ?_))
    · intro x hx; exact hx.imp (fun h => h) Or.inl
    · intro x hx
      right
      exact hx.imp (fun h => ⟨h.1,by have := h.2; omega⟩) (fun h => h)
  have ib := i.isLt
  have loc := inodeAt_val i
  have low := sec.lo
  have off (x : Word) (ge : (allocSp r k-8-8).toNat ≤ x.toNat) : ¬allocFrame (allocSp r k-8-8) i x := by
    unfold allocFrame StackPart slotRange RangeMask
    change ¬(_ ∨ _ ∨ 0x4292e0 ≤ x.toNat ∧ x.toNat < 0x4292e0+8)
    omega
  have top := fst.hi
  have le := sub8Bound sec
  have base : (allocSp r k-8-8).toNat+8 ≤ (allocSp r k-8).toNat := le
  refine ⟨a.move w ?_,b.move w ?_,c.move w ?_⟩
  all_goals
    intro x hx
    rw [num,Pipes.small_add (by omega)] at hx
    exact off x (by omega)

def metadataRange (i : Slot) (x : Word) :=
  (inodeAt i).toNat+16 ≤ x.toNat ∧ x.toNat < (inodeAt i).toNat+32

structure Metadata (r : KernelRun) (k u t : Nat) (root : Word) (i : Slot) : Prop where
  pc : Reached r t root 0x203c10
  flow : Flow r u t (metadataRange i)
  keep : ∀ j, callee j → reg (stage r t) j = reg (stage r u) j
  zero : reg (stage r t) 0 = 0
  modeSet : mode (r.state t).cpu.external i = lo (stage r k) 2
  uidSet : owner (r.state t).cpu.external i = lo (stage r k) 1
  parSet : parent (r.state t).cpu.external i = lo (stage r k) 7
  linkSet : links (r.state t).cpu.external i = 1

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t u : Nat} {root ret : Word} {i : Slot}
theorem inode_alloc_metadata (o : Ordinary r) (s : AllocCleared r k l t root ret i)
    (id : Stamped r k t u root i) (live : Resident (r.state k).cpu.external) :
    Metadata r k u (u+9) root i := by
  obtain ⟨m,w,p⟩ := s.locals id
  have mem := (live.flow s.full).flow id.flow
  have ib := i.isLt
  have loc := inodeAt_val i
  have base : reg (stage r u) 5 = reg (stage r k) 4-8 := by
    rw [id.keep 5 (by decide),s.kept 5 (by decide),s.found.bp]
  have stride : reg (stage r u) 3 = num (8296*i.val) := by
    rw [id.keep 3 (by decide),s.kept 3 (by decide),s.found.stride]
  have l16 : (inodeAt i+16).toNat = (inodeAt i).toNat+16 :=
    Pipes.small_add (a:=inodeAt i) (i:=16) (by omega)
  have l20 : (inodeAt i+20).toNat = (inodeAt i).toNat+20 :=
    Pipes.small_add (a:=inodeAt i) (i:=20) (by omega)
  have l24 : (inodeAt i+24).toNat = (inodeAt i).toNat+24 :=
    Pipes.small_add (a:=inodeAt i) (i:=24) (by omega)
  have l28 : (inodeAt i+28).toNat = (inodeAt i).toNat+28 :=
    Pipes.small_add (a:=inodeAt i) (i:=28) (by omega)
  obtain ⟨p0,r0,f0,v0⟩ := fieldCopy o id.pc m
    mem (y:=inodeAt i+16) (by omega) (by omega) 0xd0 0x222af0
    (by rw [base,allocSp,s.found.init.saved.pos]
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        exact congrArg (reg (stage r k) 4 + ·) (by decide))
    (by rw [stride]
        change num (8296*i.val) + num 0x222af0 = inodeAt i + num 16
        rw [num_add,inodeAt,num_add]; exact congrArg num (by omega))
    (by constructor; decide; decide; kernel_rfl) (by constructor; decide; decide; kernel_rfl)
  obtain ⟨p1,r1,f1,v1⟩ := fieldCopy o p0 (w.keepLow f0 (by omega))
    (mem.flow f0) (y:=inodeAt i+20) (by omega) (by omega) 0xcc 0x222af4
    (by rw [r0 5 (by decide),base,allocSp,s.found.init.saved.pos]
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        exact congrArg (reg (stage r k) 4 + ·) (by decide))
    (by rw [r0 3 (by decide),stride]
        change num (8296*i.val) + num 0x222af4 = inodeAt i + num 20
        rw [num_add,inodeAt,num_add]; exact congrArg num (by omega))
    (by constructor; decide; decide; kernel_rfl) (by constructor; decide; decide; kernel_rfl)
  obtain ⟨p2,r2,f2,v2⟩ := fieldCopy o p1 ((p.keepLow f0 (by omega)).keepLow f1 (by omega))
    ((mem.flow f0).flow f1) (y:=inodeAt i+24) (by omega) (by omega) 0xd4 0x222af8
    (by rw [r1 5 (by decide),r0 5 (by decide),base,allocSp,s.found.init.saved.pos]
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
        exact congrArg (reg (stage r k) 4 + ·) (by decide))
    (by rw [r1 3 (by decide),r0 3 (by decide),stride]
        change num (8296*i.val) + num 0x222af8 = inodeAt i + num 24
        rw [num_add,inodeAt,num_add]; exact congrArg num (by omega))
    (by constructor; decide; decide; kernel_rfl) (by constructor; decide; decide; kernel_rfl)
  obtain ⟨pc,regs,f3,v3⟩ := Dispatch.store32ImmStep o p2 (.base 3 (.d32 0x222afc)) (by decide)
    rfl rfl 1 (by constructor; decide; decide; kernel_rfl) (a:=inodeAt i+28) (P:=RangeMask (inodeAt i+28) 4)
    (by change reg (stage r (u+6)) 3 + num 0x222afc = inodeAt i + num 28
        rw [r2 3 (by decide),r1 3 (by decide),r0 3 (by decide),stride,num_add,inodeAt,num_add]
        exact congrArg num (by omega))
    ((((mem.flow f0).flow f1).flow f2).writable (by omega) (by omega)) (by omega)
    (by intro j hj; have := Pipes.small_add (a:=inodeAt i+28) (i:=j) (by omega)
        exact ⟨by omega,by omega⟩)
  have z : Changed r (u+7) root 0x203c0d 0 0 := xor32SelfStep o pc 0xc0 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have pad := nop3Step o z.dest (by constructor; decide; decide; kernel_rfl)
  have st := z.still.trans pad.still
  have fl : Flow r u (u+7) (metadataRange i) := by
    refine (((f0.allow ?_).trans (f1.allow ?_)).trans (f2.allow ?_)).trans (f3.allow ?_)
    all_goals intro x hx; unfold RangeMask at hx; unfold metadataRange; omega
  refine ⟨pad.dest,fl.trans (.plain st),?_,(pad.regs 0).trans z.val,?_,?_,?_,?_⟩
  · intro j hj
    have ne : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hj
    rw [pad.regs,z.other j ne,regs,r2 j ne,r1 j ne,r0 j ne]
  · exact (stillMemLoadEq st _ _ (by omega)).trans (keep32 f3 (by omega) (by omega)
      (keep32 f2 (by omega) (by omega) (keep32 f1 (by omega) (by omega) v0)))
  · exact (stillMemLoadEq st _ _ (by omega)).trans
      (keep32 f3 (by omega) (by omega) (keep32 f2 (by omega) (by omega) v1))
  · exact (stillMemLoadEq st _ _ (by omega)).trans (keep32 f3 (by omega) (by omega) v2)
  · exact (stillMemLoadEq st _ _ (by omega)).trans (memLoad_after_store_self v3 (by omega) (by decide) (by decide))

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l n d : Nat} {root sp src : Word} {i : Slot} {m : Ram}

def namePtr (i : Slot) (d : Nat) := inodeAt i + 40 + num d
def nameByte (m : Ram) (src : Word) (d : Nat) := memLoad m (src+num d) 8
def nameRange (i : Slot) (lo hi : Nat) (x : Word) :=
  (inodeAt i).toNat+40+lo ≤ x.toNat ∧ x.toNat < (inodeAt i).toNat+40+hi

theorem namePtr_val (i : Slot) (h : d ≤ 60) :
    (namePtr i d).toNat = (inodeAt i).toNat+40+d := by
  have := inodeAt_val i
  have := i.isLt
  have loc : (inodeAt i+40).toNat = (inodeAt i).toNat+40 :=
    Pipes.small_add (a:=inodeAt i) (i:=40) (by omega)
  rw [namePtr,num,Pipes.small_add (by omega),loc]

structure NameSource (m : Ram) (sp : Word) (i : Slot) (src : Word) (n : Nat) : Prop where
  limit : n ≤ 60
  valid : ∀ d, d ≤ n → d < 60 → Backed m (src+num d) 1 ∧
    (src+num d).toNat < 0x1600000 ∧ ¬allocFrame sp i (src+num d)
  zero : ∀ d, d ≤ n → d < 60 → (nameByte m src d = 0 ↔ d = n)

structure NameCursor (r : KernelRun) (l : Nat) (root src : Word) (i : Slot) (d : Nat) : Prop where
  pc : Reached r l root 0x203c10
  name : reg (stage r l) 12 = src
  ptr : reg (stage r l) 15 = inodeAt i+40
  index : reg (stage r l) 0 = num d

private theorem nameTest (o : Ordinary r) (s : NameCursor r l root src i d)
    (f : Flow r k l (allocFrame sp i))
    (input : NameSource (r.state k).cpu.external sp i src n)
    (le : d ≤ n) (small : d < 60) :
    Still r l (l+3) ∧ (∀ j, j ≠ 1 → reg (stage r (l+3)) j = reg (stage r l) j) ∧
    (reg (stage r (l+3)) 1).setWidth 8 = nameByte (r.state k).cpu.external src d ∧
    Reached r (l+3) root (if d = n then 0x203c2b else 0x203c19) := by
  obtain ⟨rd,lo,away⟩ := input.valid d le small
  have r1 : Backed (r.state l).cpu.external (src+num d) 1 := by
    refine ⟨rd.lo,rd.hi,?_⟩
    intro j hj
    rw [show j=0 by omega,show src+num d+BitVec.ofNat 64 0 = src+num d by simp]
    exact f.live _ (.inl lo) (by simpa using rd.live 0 (by decide))
  have a : Changed r l root 0x203c15 1 ((nameByte (r.state l).cpu.external src d).setWidth 64) :=
    movzblRexStep o s.pc 0x41 (by decide) 1 (.sib 12 (some 0) 0 .none) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      (a:=src+num d) (by change reg (stage r l) 12 + (reg (stage r l) 0 <<< 0)+0 = _
                         rw [s.name,s.index]; simp) r1
  have eq : nameByte (r.state l).cpu.external src d = nameByte (r.state k).cpu.external src d := by
    apply flowMemLoadEq f _ _ (by omega)
    intro j hj
    simpa [show j=0 by omega] using away
  have byte : (reg (stage r (l+1)) 1).setWidth 8 = nameByte (r.state k).cpu.external src d := by
    rw [a.val,eq,BitVec.setWidth_setWidth (by decide),BitVec.setWidth_eq]
  obtain ⟨b,flag⟩ := test8SelfStep o a.dest 0xc9 rfl (by decide) (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  change cc _ 4 = decide ((reg (stage r (l+1)) 1).setWidth 8 = 0) at flag
  rw [byte] at flag
  have c := cond8 o b.dest 4 0x12 _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨(a.still.trans b.still).trans c.still,fun j ne => (c.regs j).trans
    ((b.regs j).trans (a.other j ne)),?_,?_⟩
  · rw [c.regs,b.regs,byte]
  · split
    · rename_i stop; rw [decide_eq_true ((input.zero _ le small).mpr stop)] at c; exact c.dest
    · rename_i more
      rw [decide_eq_false (fun h => more ((input.zero _ le small).mp h))] at c; exact c.dest

private theorem namePut (o : Ordinary r) (h : Reached r l root 0x203c19)
    (ptr : reg (stage r l) 15 = inodeAt i+40) (idx : reg (stage r l) 0 = num d)
    (mem : Resident (r.state l).cpu.external) (small : d < 60) :
    Reached r (l+4) root (if d+1 < 60 then 0x203c10 else 0x203c26) ∧
    Flow r l (l+4) (nameRange i d (d+1)) ∧
    (∀ j, j ≠ 0 → reg (stage r (l+4)) j = reg (stage r l) j) ∧
    reg (stage r (l+4)) 0 = num (d+1) ∧
    memLoad (r.state (l+4)).cpu.external (namePtr i d) 8 = (reg (stage r l) 1).setWidth 8 := by
  have loc := namePtr_val i (d:=d) (by omega)
  have base := inodeAt_val i
  have ib := i.isLt
  obtain ⟨pc,regs,flow,written⟩ := store8RexStep o h 0x41 (by decide) 1
    (.sib 15 (some 0) 0 .none) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl) (P:=nameRange i d (d+1)) (a:=namePtr i d)
    (by change reg (stage r l) 15 + (reg (stage r l) 0 <<< 0)+0 = _
        rw [ptr,idx]; simp [namePtr])
    (mem.writable (by omega) (by omega)) (by omega)
    (by intro j hj; have := Pipes.small_add (a:=namePtr i d) (i:=j) (by omega)
        unfold nameRange; omega)
  have a : Changed r (l+1) root 0x203c20 0 (reg (stage r (l+1)) 0+1) :=
    inc64Step o pc 0x48 0xc0 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have next : reg (stage r (l+2)) 0 = num (d+1) := by
    rw [a.val,regs,idx]; exact num_add d 1
  obtain ⟨b,fl⟩ := Dispatch.cmp64Imm8Step o a.dest 0x48 0xf8 60 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have nz : cc (stage r (l+3)) 5 = decide (d+1 < 60) := by
    rw [cc,fl,condHolds_5,cmpSpec_ZF]
    change (!(reg (stage r (l+2)) 0 == (60:Word))) = _
    rw [next,Bool.eq_iff_iff,Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq]
    constructor
    · intro ne; have : d+1 ≠ 60 := fun eq => ne (congrArg num eq); omega
    · intro lt eq
      have h := congrArg BitVec.toNat eq
      rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
      change d+1 = 60 at h
      omega
  have c := cond8 o b.dest 5 0xea _ nz (by constructor; decide; decide; kernel_rfl) (by decide)
  have st := (a.still.trans b.still).trans c.still
  refine ⟨?_,flow.trans (.plain st),fun j ne => (c.regs j).trans ((b.regs j).trans
    ((a.other j ne).trans (regs j))),?_,?_⟩
  · split
    · rename_i lt; rw [decide_eq_true lt] at c; exact c.dest
    · rename_i ge; rw [decide_eq_false ge] at c; exact c.dest
  · rw [c.regs,b.regs,next]
  · exact (stillMemLoadEq st _ _ (by omega)).trans
      (memLoad_after_store_self written (by omega) (by decide) (by decide))

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t n d : Nat} {root sp src : Word} {i : Slot}

private theorem nameSub (sp : Word) {x : Word} (hx : nameRange i d n x) (hn : n ≤ 61) :
    allocFrame sp i x := by
  unfold nameRange at hx
  exact .inr (.inl ⟨by omega,by omega⟩)

structure NameCopied (r : KernelRun) (k l t : Nat) (root src : Word) (i : Slot) (d n : Nat) : Prop where
  pc : Reached r t root 0x203c2b
  flow : Flow r l t (nameRange i d n)
  keep : ∀ j, callee j → reg (stage r t) j = reg (stage r l) j
  len : reg (stage r t) 0 = num n
  bytes : ∀ j, d ≤ j → j < n →
    memLoad (r.state t).cpu.external (namePtr i j) 8 = nameByte (r.state k).cpu.external src j

private theorem nameLoop (o : Ordinary r)
    (input : NameSource (r.state k).cpu.external sp i src n)
    (mem : Resident (r.state k).cpu.external)
    (budget : Nat) (enough : 60 ≤ d+budget)
    (s : NameCursor r l root src i d) (f : Flow r k l (allocFrame sp i))
    (le : d ≤ n) (small : d < 60) : ∃ t, NameCopied r k l t root src i d n := by
  induction budget generalizing d l with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨st,regs,byte,h⟩ := nameTest o s f input le small
    have no (j : BitVec 5) (hj : callee j) : j ≠ 1 ∧ j ≠ 0 :=
      (by decide +kernel : ∀ j : BitVec 5, callee j → j ≠ 1 ∧ j ≠ 0) j hj
    by_cases done : d = n
    · rw [ite_eq_left done] at h
      exact ⟨_,h,.plain st,fun j hj => regs j (no j hj).1,
        (regs 0 (by decide)).trans (s.index.trans (congrArg num done)),fun j lo hi => by omega⟩
    rw [ite_eq_right done] at h
    have front := f.trans (.plain st)
    obtain ⟨a,step,kept,idx,w⟩ := namePut (i:=i) (d:=d) o h
      ((regs 15 (by decide)).trans s.ptr) ((regs 0 (by decide)).trans s.index) (mem.flow front) small
    have limit := input.limit
    have rest : ∃ t, NameCopied r k (l+7) t root src i (d+1) n := by
      by_cases more : d+1 < 60
      · rw [ite_eq_left more] at a
        exact ih (by omega)
          ⟨a,(kept 12 (by decide)).trans ((regs 12 (by decide)).trans s.name),
            (kept 15 (by decide)).trans ((regs 15 (by decide)).trans s.ptr),idx⟩
          (front.trans (step.allow (fun _ hx => nameSub sp hx (by omega)))) (by omega) more
      · rw [ite_eq_right more] at a
        have c : Changed r (l+7) root 0x203c2b 0 (num 60) :=
          mov32Imm32Step o a 0xb8 (by unfold MovImmOpcode; decide) 60 (by constructor; decide; decide; kernel_rfl)
        exact ⟨_,c.dest,.plain c.still,fun j hj => c.other j (no j hj).2,
          c.val.trans (congrArg num (by omega)),fun j lo hi => by omega⟩
    obtain ⟨t,tail⟩ := rest
    refine ⟨t,tail.pc,(Flow.plain st).trans ((step.allow ?_).trans (tail.flow.allow ?_)),
      fun j hj => (tail.keep j hj).trans ((kept j (no j hj).2).trans (regs j (no j hj).1)),tail.len,?_⟩
    · intro x hx; unfold nameRange at hx ⊢; omega
    · intro x hx; unfold nameRange at hx ⊢; omega
    · intro j lo hi
      by_cases eq : j = d
      · subst j
        have := namePtr_val i (d:=d) (by omega)
        have := inodeAt_val i
        have := i.isLt
        refine (flowMemLoadEq tail.flow _ 8 (by omega) ?_).trans (w.trans byte)
        intro h hh hx
        have := Pipes.small_add (a:=namePtr i d) (i:=h) (by omega)
        unfold nameRange at hx
        omega
      exact tail.bytes j (by omega) hi
end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t n : Nat} {root sp src : Word} {i : Slot}

structure NameWritten (r : KernelRun) (k l t : Nat) (root src : Word) (i : Slot) (n : Nat) : Prop where
  pc : Reached r t root 0x203c5b
  flow : Flow r l t (nameRange i 0 (n+1))
  keep : ∀ j, callee j → reg (stage r t) j = reg (stage r l) j
  result : reg (stage r t) 0 = num i.val
  bytes : ∀ j < n, memLoad (r.state t).cpu.external (namePtr i j) 8 =
    nameByte (r.state k).cpu.external src j
  nul : memLoad (r.state t).cpu.external (namePtr i n) 8 = 0

theorem inode_alloc_name (o : Ordinary r)
    (input : NameSource (r.state k).cpu.external sp i src n)
    (mem : Resident (r.state k).cpu.external)
    (s : NameCursor r l root src i 0) (f : Flow r k l (allocFrame sp i))
    (stride : reg (stage r l) 3 = num (8296*i.val))
    (idx : reg (stage r l) 14 = num i.val) (free : reg (stage r l) 13 = 0) :
    ∃ t, NameWritten r k l t root src i n := by
  obtain ⟨t,tail⟩ := nameLoop o input mem 60 (by omega) s f (by omega) (by decide)
  have limit := input.limit
  have loc := namePtr_val i limit
  have := inodeAt_val i
  have := i.isLt
  have pre := f.trans (tail.flow.allow (fun _ hx => nameSub sp hx (by omega)))
  have a : Changed r t root 0x203c2d 0 ((lo (stage r t) 0).setWidth 64) :=
    mov32RRStep o tail.pc 0xc0 rfl (by constructor; decide; decide; kernel_rfl)
  have len : reg (stage r (t+1)) 0 = num n := by
    rw [a.val,lo,tail.len]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,num,BitVec.toNat_ofNat]
    omega
  obtain ⟨pc,regs,st,after⟩ := store8ImmStep o a.dest (.sib 3 (some 0) 0 (.d32 0x222b08))
    (by decide) rfl rfl 0 (by constructor; decide; decide; kernel_rfl) (a:=namePtr i n) (P:=nameRange i n (n+1))
    (by change reg (stage r (t+1)) 3 + (reg (stage r (t+1)) 0 <<< 0) + num 0x222b08 = _
        rw [a.other 3 (by decide),tail.keep 3 (by decide),stride,len,BitVec.shiftLeft_zero]
        change _ = inodeAt i+num 40+num n
        rw [inodeAt,num_add,num_add,num_add,num_add]
        exact congrArg num (by omega))
    ((mem.flow (pre.trans (.plain a.still))).writable (by omega) (by omega)) (by omega)
    (by intro j hj; have := Pipes.small_add (a:=namePtr i n) (i:=j) (by omega)
        unfold nameRange; omega)
  have b : Changed r (t+2) root 0x203c38 0 (reg (stage r (t+2)) 14) :=
    mov64RRStep o pc 0x4c 0xf0 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨c,z,_⟩ := test64SelfStep o b.dest 0x4d 0xed (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have zero : cc (stage r (t+4)) 4 = true := by
    change cc _ 4 = decide (reg (stage r (t+3)) 13 = 0) at z
    rw [z,b.other 13 (by decide),regs,a.other 13 (by decide),tail.keep 13 (by decide),free]; rfl
  have e := cond8 o c.dest 4 0x1e true zero (by constructor; decide; decide; kernel_rfl) (by decide)
  have endAt := (b.still.trans c.still).trans e.still
  have rest := ((Flow.plain a.still).trans st).trans (.plain endAt)
  refine ⟨_,e.dest,(tail.flow.allow ?_).trans (rest.allow ?_),?_,?_,?_,?_⟩
  · intro x hx; unfold nameRange at hx ⊢; omega
  · intro x hx; unfold nameRange at hx ⊢; omega
  · intro j hj
    have ne : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hj
    rw [e.regs,c.regs,b.other j ne,regs,a.other j ne,tail.keep j hj]
  · rw [e.regs,c.regs,b.val,regs,a.other 14 (by decide),tail.keep 14 (by decide),idx]
  · intro j hj
    have := namePtr_val i (d:=j) (by omega)
    refine (flowMemLoadEq rest _ 8 (by omega) ?_).trans (tail.bytes j (by omega) hj)
    intro h hh hx
    have := Pipes.small_add (a:=namePtr i j) (i:=h) (by omega)
    unfold nameRange at hx
    omega
  · exact (stillMemLoadEq endAt _ _ (by omega)).trans
      (memLoad_after_store_self after (by omega) (by decide) (by decide))

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t u z w n : Nat} {root ret : Word} {i : Slot}

private theorem clearToStamp (a : AllocCleared r k l t root ret i)
    (b : Stamped r k t u root i) (c : Metadata r k u z root i) :
    Flow r (k+7) z (allocFrame (allocSp r k) i) := by
  have b1 : (allocSp r k-8).toNat+8 ≤ (allocSp r k).toNat :=
    sub8Bound a.found.init.saved.stack.free.fst
  have b2 : (allocSp r k-8-8).toNat+8 ≤ (allocSp r k-8).toNat :=
    sub8Bound a.found.init.saved.stack.free.rest.fst
  have early := a.found.init.flow.trans (.plain a.found.scan)
  refine ((((early.allow fun _ hx => .inl hx).trans (a.flow.allow ?_)).trans
    (b.flow.allow ?_))).trans (c.flow.allow ?_)
  · intro x hx
    exact hx.imp (fun h => ⟨h.1,by have := h.2; omega⟩) Or.inl
  · intro x hx
    right
    exact hx.imp (fun h => ⟨h.1,by have := h.2; omega⟩) (fun h => h)
  · intro x hx
    unfold metadataRange at hx
    exact .inr (.inl ⟨by omega,by omega⟩)

private theorem widenAlloc (s : Saved r k root ret .alloc 3)
    (flow : Flow r (k+7) l (allocFrame (allocSp r k) i)) :
    Flow r k l (allocFrame (reg (stage r k) 4) i) := by
  refine (s.flow.allow fun _ hx => .inl hx).trans (flow.allow ?_)
  intro x hx
  exact hx.imp (fun h => ⟨h.1,Nat.lt_of_lt_of_le h.2 s.bound⟩) id

private theorem allocReturn (o : Ordinary r) (s : Saved r k root ret .alloc 3)
    (low : ret.toNat < 2^32) (pc : Reached r l root 0x203c5b)
    (pos : reg (stage r l) 4 = allocSp r k-24)
    (val : reg (stage r l) 0 = num i.val)
    (flow : Flow r (k+7) l (allocFrame (allocSp r k) i)) :
    SyscallResult r k (l+8) root ret (reg (stage r k) 4) (num i.val)
      (allocFrame (reg (stage r k) 4) i) ∧ Still r l (l+8) := by
  have a : Changed r l root 0x203c5f 4 (reg (stage r l) 4+24) :=
    add64Imm8Step o pc 0x48 0xc4 24 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have ptr : reg (stage r (l+1)) 4 = allocSp r k := by rw [a.val,pos,BitVec.sub_add_cancel]
  have body := flow.trans (.plain a.still)
  have above : Pipes.Above (r.state (l+1)).cpu.external (r.state (k+7)).cpu.external (allocSp r k) := by
    intro x ge hi
    have := inodeAt_val i
    have := i.isLt
    have lo : 0x1200000 ≤ (allocSp r k).toNat := s.stack.words.first.lo
    refine body.frame _ (.inl hi) ?_
    unfold allocFrame StackPart slotRange RangeMask
    change ¬(_ ∨ _ ∨ 0x4292e0 ≤ x.toNat ∧ x.toNat < 0x4292e0+8)
    omega
  have endAt := restoreFrame .alloc o a.dest (ptr.trans s.pos)
    (s.stack.words.survive ⟨above,ptr⟩) low
  have tail := a.still.trans endAt.steps
  exact ⟨⟨endAt.dest,endAt.ptr,endAt.answer.trans ((a.other 0 (by decide)).trans val),endAt.saved,
    (widenAlloc s flow).trans (.plain tail)⟩,tail⟩

structure NewInode (r : KernelRun) (k t : Nat) (i : Slot) (n : Nat) : Prop where
  limit : n ≤ 60
  id : generation (r.state t).cpu.external i = nextId (r.state k).cpu.external
  next : nextId (r.state t).cpu.external = nextId (r.state k).cpu.external + 1
  modeSet : mode (r.state t).cpu.external i = lo (stage r k) 2
  uidSet : owner (r.state t).cpu.external i = lo (stage r k) 1
  parSet : parent (r.state t).cpu.external i = lo (stage r k) 7
  linkSet : links (r.state t).cpu.external i = 1
  name : ∀ j < n, memLoad (r.state t).cpu.external (namePtr i j) 8 =
    nameByte (r.state k).cpu.external (reg (stage r k) 6) j
  nul : memLoad (r.state t).cpu.external (namePtr i n) 8 = 0
  zeros : ∀ j < 8296, (8 ≤ j ∧ j < 16 ∨ 32 ≤ j ∧ j < 40 ∨ 40+n < j) →
    (r.state t).cpu.external[inodeAt i+num j]? = some 0
end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t u z w n : Nat} {root ret : Word} {i : Slot}

private theorem newInode (a : AllocCleared r k l t root ret i)
    (b : Stamped r k t u root i) (c : Metadata r k u z root i)
    (d : NameWritten r k z w root (reg (stage r k) 6) i n)
    (endAt : Still r w (w+8)) (limit : n ≤ 60) :
    NewInode r k (w+8) i n := by
  have ib := i.isLt
  have loc := inodeAt_val i
  have top : (inodeAt i).toNat+8296 ≤ 0x4292e0 := by omega
  have latest := d.flow.trans (Flow.plain endAt)
  have header (x : Word) (bits : Nat)
      (bd : x.toNat+bits/8 ≤ (inodeAt i).toNat+40 ∨
        0x4292e0 ≤ x.toNat ∧ x.toNat+bits/8 ≤ 0x4292e8) :
      memLoad (r.state (w+8)).cpu.external x bits = memLoad (r.state z).cpu.external x bits := by
    refine flowMemLoadEq latest x bits (by omega) ?_
    intro j hj hx
    have := Pipes.small_add (a:=x) (i:=j) (by omega)
    unfold nameRange at hx
    omega
  have ids (x : Word) (bd : x = inodeAt i ∨ x = 0x4292e0) :
      memLoad (r.state (w+8)).cpu.external x 64 = memLoad (r.state u).cpu.external x 64 := by
    have le : x.toNat = (inodeAt i).toNat ∨ x.toNat = 0x4292e0 := by
      rcases bd with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    refine (header x 64 (by omega)).trans (flowMemLoadEq c.flow x 64 (by omega) ?_)
    intro j hj hx
    have := Pipes.small_add (a:=x) (i:=j) (by omega)
    unfold metadataRange at hx
    omega
  refine ⟨limit,(ids _ (.inl rfl)).trans b.id,(ids _ (.inr rfl)).trans b.next,?_,?_,?_,?_,?_,?_,?_⟩
  · have eq : (inodeAt i+16).toNat = (inodeAt i).toNat+16 :=
      Pipes.small_add (a:=inodeAt i) (i:=16) (by omega)
    exact (header (inodeAt i+16) 32 (by omega)).trans c.modeSet
  · have eq : (inodeAt i+20).toNat = (inodeAt i).toNat+20 :=
      Pipes.small_add (a:=inodeAt i) (i:=20) (by omega)
    exact (header (inodeAt i+20) 32 (by omega)).trans c.uidSet
  · have eq : (inodeAt i+24).toNat = (inodeAt i).toNat+24 :=
      Pipes.small_add (a:=inodeAt i) (i:=24) (by omega)
    exact (header (inodeAt i+24) 32 (by omega)).trans c.parSet
  · have eq : (inodeAt i+28).toNat = (inodeAt i).toNat+28 :=
      Pipes.small_add (a:=inodeAt i) (i:=28) (by omega)
    exact (header (inodeAt i+28) 32 (by omega)).trans c.linkSet
  · intro j hj
    have := namePtr_val i (d:=j) (by omega)
    exact (stillMemLoadEq endAt _ _ (by omega)).trans (d.bytes j hj)
  · have := namePtr_val i limit
    exact (stillMemLoadEq endAt _ _ (by omega)).trans d.nul
  · intro j hj outside
    have addr : (inodeAt i+num j).toNat = (inodeAt i).toNat+j := Pipes.small_add (by omega)
    rw [latest.frame _ (.inl (by omega)) (by unfold nameRange; omega),
      c.flow.frame _ (.inl (by omega)) (by unfold metadataRange; omega),
      b.flow.frame _ (.inl (by omega)) ?_,a.bytes j hj]
    unfold stampRange RangeMask
    change ¬(_ ∨ 0x4292e0 ≤ _ ∧ _)
    omega

theorem inode_alloc_success (o : Ordinary r) (h : Entering r k root 0x203b60 ret 11)
    (live : Resident (r.state k).cpu.external)
    (valid : nextId (r.state k).cpu.external ≠ 0xffffffffffffffff)
    (first : FirstFree (r.state k).cpu.external i)
    (input : NameSource (r.state k).cpu.external (reg (stage r k) 4) i (reg (stage r k) 6) n) :
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) (num i.val)
      (allocFrame (reg (stage r k) 4) i) ∧ NewInode r k t i n := by
  have entry : Entering r k root 0x203b60 ret 9 := ⟨h.dest,h.stack.limit (by decide),h.low⟩
  rcases inode_alloc_select o entry live valid with ⟨full,_⟩|⟨j,l,found⟩
  · exact False.elim (full i first.nonzero first.free)
  have eq : i = j := by
    have x : ¬i.val < j.val := fun lt => found.first.earlier i first.nonzero lt first.free
    have y : ¬j.val < i.val := fun lt => first.earlier j found.first.nonzero lt found.first.free
    exact Fin.ext (by omega)
  subst j
  obtain ⟨t,a⟩ := inode_alloc_clear o found live h.stack.free
  have b := inode_alloc_stamp o a live
  have c := inode_alloc_metadata o a b live
  have pre := clearToStamp a b c
  have keep (j : BitVec 5) (hj : callee j) :=
    (c.keep j hj).trans ((b.keep j hj).trans (a.kept j hj))
  obtain ⟨w,d⟩ := inode_alloc_name o input live
    ⟨c.pc,(keep 12 (by decide)).trans found.name,(keep 15 (by decide)).trans found.addr,c.zero⟩
    (widenAlloc found.init.saved pre) ((keep 3 (by decide)).trans found.stride)
    ((keep 14 (by decide)).trans found.idx) ((keep 13 (by decide)).trans found.zero)
  have limit := input.limit
  have body := pre.trans (d.flow.allow (fun _ hx => nameSub _ hx (by omega)))
  obtain ⟨back,st⟩ := allocReturn o found.init.saved h.low d.pc
    ((d.keep 4 (by decide)).trans ((keep 4 (by decide)).trans found.ptr)) d.result body
  exact ⟨_,back,newInode a b c d st limit⟩

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k t n : Nat} {root ret : Word} {i : Slot}

theorem NewInode.empty (a : NewInode r k t i n) :
    fileSize (r.state t).cpu.external i = 0 ∧
    ∀ j < 2048, blockNo (r.state t).cpu.external i j = 0 := by
  let m := (r.state t).cpu.external
  constructor
  · have value : memLoad m (inodeAt i + num 8) 64 = 0#64 := by
      refine (memLoad_eq_of_bytes m (memStore m (inodeAt i+num 8) (0#64)) _ 64 ?_).trans
        (memLoad_memStore m _ (by decide) (by decide) _)
      intro j hj
      rw [memStore_getElem?_self m _ (0#64) (by decide) j hj]
      have zb : storedByte (0#64) j = 0 :=
        (by decide +kernel : ∀ j : Fin 8, storedByte (0#64) j.val = 0) ⟨j,hj⟩
      change m[inodeAt i+num 8+num j]? = some _
      rw [BitVec.add_assoc,num_add,zb]
      exact a.zeros _ (by omega) (by omega)
    exact congrArg BitVec.toNat value
  · intro j hj
    let x := inodeAt i+num (104+4*j)
    have value : memLoad m x 32 = 0#32 := by
      refine (memLoad_eq_of_bytes m (memStore m x (0#32)) _ 32 ?_).trans
        (memLoad_memStore m x (by decide) (by decide) _)
      intro z hz
      rw [memStore_getElem?_self m _ (0#32) (by decide) z hz]
      have zb : storedByte (0#32) z = 0 :=
        (by decide +kernel : ∀ j : Fin 4, storedByte (0#32) j.val = 0) ⟨z,hz⟩
      change m[inodeAt i+num (104+4*j)+num z]? = some _
      rw [BitVec.add_assoc,num_add,zb]
      exact a.zeros _ (by omega) (by have : n ≤ 60 := a.limit; omega)
    exact congrArg BitVec.toNat value

theorem inode_alloc (o : Ordinary r) (h : Entering r k root 0x203b60 ret 11)
    (live : Resident (r.state k).cpu.external)
    (input : ∀ i, FirstFree (r.state k).cpu.external i →
      NameSource (r.state k).cpu.external (reg (stage r k) 4) i (reg (stage r k) 6) n) :
    let m := (r.state k).cpu.external
    let sp := reg (stage r k) 4
    ((nextId m = 0xffffffffffffffff ∨ fullTable m) ∧
      ∃ t, SyscallResult r k t root ret sp 0xffffffffffffffe4 (StackPart sp)) ∨
    (nextId m ≠ 0xffffffffffffffff ∧ ∃ i t, FirstFree m i ∧
      SyscallResult r k t root ret sp (num i.val) (allocFrame sp i) ∧ NewInode r k t i n) := by
  have entry : Entering r k root 0x203b60 ret 9 := ⟨h.dest,h.stack.limit (by decide),h.low⟩
  by_cases bad : nextId (r.state k).cpu.external = 0xffffffffffffffff
  · exact .inl ⟨.inl bad,inode_alloc_enospc o entry live (.inl bad)⟩
  rcases inode_alloc_select o entry live bad with ⟨full,done⟩|⟨j,l,found⟩
  · exact .inl ⟨.inr full,done⟩
  obtain ⟨u,done,new⟩ := inode_alloc_success o h live bad found.first (input j found.first)
  exact .inr ⟨bad,j,u,found.first,done,new⟩

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k : Nat} {root a p : Word} {P : Word → Prop}
theorem statStore32ImmStep (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
    (imm : BitVec 32)
    (part : Slice p (0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)))
    (eq : am.addr (stage r k) (p + num (6 + am.tail.length)) = a)
    (wr : Writable (r.state k).cpu.external a 4)
    (hi : a.toNat + 4 ≤ 0x1600000)
    (mask : ∀ j < 4, P (a + BitVec.ofNat 64 j)) :
    Reached r (k+1) root (p + num (6 + am.tail.length)) ∧
    (∀ j, reg (stage r (k+1)) j = reg (stage r k) j) ∧
    Flow r k (k+1) P ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k+1)).cpu.external[x]? = (memStore (r.state k).cpu.external a imm)[x]?) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let wr' : Writable (stage r k).external.ram a 4 := by rw [stage_ram]; exact wr
  rw [←eq] at wr'
  obtain ⟨t, st⟩ := store h (p + num (6 + am.tail.length)) imm wr'
    (mov_m32_imm32_effect_step_data p am hv hx hb imm)
    (mov_m32_imm32_effect_exact_data p am hv hx hb imm)
    ⟨h.pc, wr'.valid root⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (by intro j; simp [movM32Imm32Effect])
  rw [eq] at st
  exact statStoreFlow o h.covered st hi mask

end Ramfs

end JobChannel.HTTPS.Agent.Low
