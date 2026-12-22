import Harness.Proofs.OfilePut

set_option autoImplicit false
set_option maxHeartbeats 1600000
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
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (cmp64Imm8Step)
open _root_.JobChannel.HTTPS.Agent.Low.Trap (mov64Imm32Step)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)

variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}

def FdValidTable (m : Ram) (slot : Fin 16) : Prop :=
  ∀ j : Fin 32, fdOfile m slot j ≤ 128

structure SyscallResult (r : KernelRun) (k l : Nat) (root ret sp retval : Word) (P : Word → Prop) : Prop where
  dest : Reached r l root ret
  rsp : reg (stage r l) 4 = sp + 8
  rax : reg (stage r l) 0 = retval
  callee : ∀ j, callee j → j ≠ 4 → reg (stage r l) j = reg (stage r k) j
  flow : Flow r k l P

def FdLifecycleMask (sp : Word) (slot : Fin 16) (x : Word) : Prop :=
  StackPart sp x ∨ ProcFdBytes slot x ∨ AllOfileBytes x ∨ AllPipeBytes x ∨ RamfsBytes x

def SysClosePipeMask (sp : Word) (slot : Fin 16) (fd : Fin 32) (idx : Fin 128) (p : Fin 16) (x : Word) : Prop :=
  StackPart sp x ∨ FdSlotBytes slot fd x ∨ OfileBytes idx x ∨ PipeBytes p x

theorem fdLifecycleMask_of_ofilePut {sp0 : Word} (hle : sp0.toNat ≤ sp.toNat)
    (slot : Fin 16) (idx : Fin 128) {x : Word} (h : OfilePutMask sp0 idx x) :
    FdLifecycleMask sp slot x := by
  rcases h with hs | ho | hp | hr
  · exact .inl ⟨hs.1, Nat.lt_of_lt_of_le hs.2 hle⟩
  · exact .inr (.inr (.inl (ofileBytes_toAll idx ho)))
  · exact .inr (.inr (.inr (.inl hp)))
  · exact .inr (.inr (.inr (.inr hr)))

theorem fdLifecycleMask_offOtherProcFd (sp : Word) {s1 s2 : Fin 16} (ne : s1 ≠ s2)
    (j : Fin 32) (b : Nat) (hb : b < 4) :
    ¬ FdLifecycleMask sp s1 (fdAddr s2 j + BitVec.ofNat 64 b) := by
  have h2 := fdAddr_val s2 j
  have hs1 := s1.isLt; have hs2 := s2.isLt; have hj := j.isLt
  have hne : s1.val ≠ s2.val := fun e => ne (Fin.ext e)
  have ha := small_add (a := fdAddr s2 j) (i := b) (by omega)
  rintro (hs | hp | ho | hpi | hr)
  · have := hs.1; omega
  · have := procFdBytes_bounds s1 hp; omega
  · unfold AllOfileBytes at ho; omega
  · unfold AllPipeBytes at hpi; omega
  · unfold RamfsBytes at hr; omega

theorem fdLifecycleMask_offStackAbove (sp : Word) (slot : Fin 16) {a : Word}
    (ge : sp.toNat ≤ a.toNat) (lt : a.toNat < 0x1600000) (spLo : 0x1200000 ≤ sp.toNat) :
    ¬ FdLifecycleMask sp slot a := by
  have hs := slot.isLt
  rintro (hs' | hp | ho | hpi | hr)
  · have := hs'.2; omega
  · have := procFdBytes_bounds slot hp; omega
  · unfold AllOfileBytes at ho; omega
  · unfold AllPipeBytes at hpi; omega
  · unfold RamfsBytes at hr; omega

theorem sysClosePipeMask_offOtherPipe (sp : Word) (slot : Fin 16) (fd : Fin 32)
    (idx : Fin 128) {p : Fin 16} (e : Harness.Pipe) (ne : bootPipe e ≠ p) {x : Word}
    (hlo : (Pipes.base e).toNat ≤ x.toNat) (hhi : x.toNat < (Pipes.base e).toNat + 4120) :
    ¬ SysClosePipeMask sp slot fd idx p x := by
  have hbe : pipeAddr (bootPipe e) = Pipes.base e := pipeAddr_bootPipe e
  have hbp := pipeAddr_bounds (bootPipe e)
  have hfd := fdAddr_bounds slot fd
  have ho := ofileAddr_bounds idx
  have hd := pipeAddr_disjoint ne
  rw [hbe] at hbp hd
  rintro (hs | hfs | hob | hp)
  · have := hs.1; omega
  · unfold FdSlotBytes RangeMask at hfs; omega
  · unfold OfileBytes RangeMask at hob; omega
  · unfold PipeBytes RangeMask at hp; omega

theorem fdSlotStoreMask (slot : Fin 16) (fd : Fin 32) (off n : Nat) (ho : off + n ≤ 4)
    (j : Nat) (hj : j < n) : FdSlotBytes slot fd (fdAddr slot fd + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  have hb := fdAddr_bounds slot fd
  have h1 := small_add (a := fdAddr slot fd) (i := off) (by omega)
  have h2 := small_add (a := fdAddr slot fd + BitVec.ofNat 64 off) (i := j) (by omega)
  unfold FdSlotBytes RangeMask
  omega

theorem fdReadPreserved_of_flow {s : Fin 16} {j : Fin 32} (fl : Flow r k l P)
    (off : ∀ b < 4, ¬ P (fdAddr s j + BitVec.ofNat 64 b)) :
    fdOfile (r.state l).cpu.external s j = fdOfile (r.state k).cpu.external s j ∧
    fdFlags (r.state l).cpu.external s j = fdFlags (r.state k).cpu.external s j := by
  have hb := fdAddr_bounds s j
  constructor
  · unfold fdOfile
    rw [flowMemLoadEq fl (fdAddr s j) 16 (by omega) (fun b hb' => off b (by omega))]
  · unfold fdFlags
    rw [fdFlagsAddr_eq]
    refine flowMemLoadEq fl (fdAddr s j + 2) 8 (by rw [← fdFlagsAddr_eq, fdFlagsAddr_val]; omega) ?_
    intro b hb'
    have hadd : fdAddr s j + 2 + BitVec.ofNat 64 b = fdAddr s j + BitVec.ofNat 64 (2 + b) := by
      rw [BitVec.add_assoc, show (2 : Word) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
    rw [hadd]; exact off (2 + b) (by omega)

theorem fdReadPreserved_still (st : Still r k l) (s : Fin 16) (j : Fin 32) :
    fdOfile (r.state l).cpu.external s j = fdOfile (r.state k).cpu.external s j ∧
    fdFlags (r.state l).cpu.external s j = fdFlags (r.state k).cpu.external s j :=
  fdReadPreserved_of_flow (P := fun _ => False) (Flow.plain st) (fun _ _ h => h)

theorem fdReadPreserved_otherSlot {s1 : Fin 16} (fl : Flow r k l (FdLifecycleMask sp s1))
    {s2 : Fin 16} (ne : s1 ≠ s2) (j : Fin 32) :
    fdOfile (r.state l).cpu.external s2 j = fdOfile (r.state k).cpu.external s2 j ∧
    fdFlags (r.state l).cpu.external s2 j = fdFlags (r.state k).cpu.external s2 j :=
  fdReadPreserved_of_flow fl (fun b hb => fdLifecycleMask_offOtherProcFd sp ne j b hb)

theorem fdReadPreserved_ofilePut {sp0 : Word} {idx : Fin 128}
    (fl : Flow r k l (OfilePutMask sp0 idx)) (s : Fin 16) (j : Fin 32) :
    fdOfile (r.state l).cpu.external s j = fdOfile (r.state k).cpu.external s j ∧
    fdFlags (r.state l).cpu.external s j = fdFlags (r.state k).cpu.external s j :=
  fdReadPreserved_of_flow fl (fun b hb => ofilePutMask_offProcFd sp0 idx s j b hb)

theorem fdReadPreserved_stack {sp0 : Word} (fl : Flow r k l (StackPart sp0)) (s : Fin 16) (j : Fin 32) :
    fdOfile (r.state l).cpu.external s j = fdOfile (r.state k).cpu.external s j ∧
    fdFlags (r.state l).cpu.external s j = fdFlags (r.state k).cpu.external s j :=
  fdReadPreserved_of_flow fl (fun b hb hs => by
    have hfd := fdAddr_bounds s j
    have ha := small_add (a := fdAddr s j) (i := b) (by omega)
    have := hs.1; omega)

theorem fdReadPreserved_otherFd {s1 s2 : Fin 16} {f1 f2 : Fin 32} (ne : s1 ≠ s2 ∨ f1 ≠ f2)
    (fl : Flow r k l (FdSlotBytes s1 f1)) :
    fdOfile (r.state l).cpu.external s2 f2 = fdOfile (r.state k).cpu.external s2 f2 ∧
    fdFlags (r.state l).cpu.external s2 f2 = fdFlags (r.state k).cpu.external s2 f2 :=
  fdReadPreserved_of_flow fl (fun b hb hfs => by
    have h2 := fdAddr_bounds s2 f2
    have hd := fdAddr_disjoint ne
    have ha := small_add (a := fdAddr s2 f2) (i := b) (by omega)
    unfold FdSlotBytes RangeMask at hfs; omega)

private theorem pipeIdxValid_after_fdFlow {slot : Fin 16} (fl : Flow r k l (fun x => StackPart sp x ∨ ProcFdBytes slot x))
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
        rcases h with hs | hp
        · have := hs.1; omega
        · have := procFdBytes_bounds slot hp; have := slot.isLt; omega)
  have hrEq : ofileRefs (r.state l).cpu.external idx = ofileRefs (r.state k).cpu.external idx := by
    have := off 0 (by decide); rwa [BitVec.add_zero] at this
  have hkEq : ofileKind (r.state l).cpu.external idx = ofileKind (r.state k).cpu.external idx := off 4 (by decide)
  have hiEq : ofileIdx (r.state l).cpu.external idx = ofileIdx (r.state k).cpu.external idx := off 8 (by decide)
  rw [hiEq]; exact hv idx (hrEq ▸ hr) (hkEq ▸ hk)

private theorem b202ac0 : Slice 0x202ac0 [0x48, 0xc7, 0xc0, 0xf7, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202ac7 : Slice 0x202ac7 [0x48, 0x83, 0xfe, 0x1f] := by constructor; decide; decide; kernel_rfl
private theorem b202acb : Slice 0x202acb [0x77, 0x1d] := by constructor; decide; decide; kernel_rfl
private theorem b202acd : Slice 0x202acd [0xb8, 0x7f, 0xff, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202ad2 : Slice 0x202ad2 [0x03, 0x84, 0xb7, 0x08, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202ad9 : Slice 0x202ad9 [0x31, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b202adb : Slice 0x202adb [0x66, 0x83, 0xf8, 0x80] := by constructor; decide; decide; kernel_rfl
private theorem b202adf : Slice 0x202adf [0x0f, 0x93, 0xc1] := by constructor; decide; decide; kernel_rfl
private theorem b202ae2 : Slice 0x202ae2 [0x48, 0x8d, 0x04, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b202ae6 : Slice 0x202ae6 [0x48, 0x83, 0xc0, 0xf7] := by constructor; decide; decide; kernel_rfl
private theorem b202aea : Slice 0x202aea [0x48, 0x85, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b202aed : Slice 0x202aed [0x74, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b202aef : Slice 0x202aef [0xc3] := by constructor; decide; decide; kernel_rfl
private theorem b202af0 : Slice 0x202af0 [0x89, 0xf1] := by constructor; decide; decide; kernel_rfl
private theorem b202af2 : Slice 0x202af2 [0x0f, 0xb7, 0x84, 0x8f, 0x08, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202afa : Slice 0x202afa [0x66, 0xc7, 0x84, 0x8f, 0x08, 0x03, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202b04 : Slice 0x202b04 [0xc6, 0x84, 0x8f, 0x0a, 0x03, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202b0c : Slice 0x202b0c [0x85, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b202b0e : Slice 0x202b0e [0x74, 0x11] := by constructor; decide; decide; kernel_rfl
private theorem b202b10 : Slice 0x202b10 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b202b11 : Slice 0x202b11 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b202b14 : Slice 0x202b14 [0xff, 0xc8] := by constructor; decide; decide; kernel_rfl
private theorem b202b16 : Slice 0x202b16 [0x89, 0xc7] := by constructor; decide; decide; kernel_rfl
private theorem b202b18 : Slice 0x202b18 [0xe8, 0xc3, 0xf6, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202b1d : Slice 0x202b1d [0x31, 0xc0] := by constructor; decide; decide; kernel_rfl
private theorem b202b1f : Slice 0x202b1f [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b202b20 : Slice 0x202b20 [0xc3] := by constructor; decide; decide; kernel_rfl

private theorem sys_close_validate_gt31 (o : Ordinary r) (h : Reached r k root 0x202ac0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (hgt : 31 < (reg (stage r k) 6).toNat) :
    SyscallResult r k (k + 6) root ret sp 0xfffffffffffffff7 (fun _ => False) := by
  have s0 := mov64Imm32Step o h 0x48 0xc0 (by decide) rfl rfl 0xfffffff7#32 b202ac0
  have hrax1 : reg (stage r (k + 1)) 0 = 0xfffffffffffffff7 := s0.val
  obtain ⟨s1, hf1⟩ := cmp64Imm8Step o s0.dest 0x48 0xfe 0x1f (by decide) rfl rfl b202ac7
  have hja2 : cc (stage r (k + 2)) 7 = true := by
    rw [cc, hf1]; change condHolds 7 (cmpSpec (reg (stage r (k + 1)) 6) 31#64) = true
    rw [s0.other 6 (by decide), cmpSpec_ja]
    exact decide_eq_true (by change 31 < (reg (stage r k) 6).toNat; exact hgt)
  have s2 := cond8 o s1.dest 7 0x1d true hja2 b202acb (by decide)
  obtain ⟨s3, hzf4, _⟩ := test64SelfStep o s2.dest 0x48 0xc0 (by decide) rfl rfl b202aea
  have hzf4' : cc (stage r (k + 4)) 4 = false := by
    rw [hzf4]; change decide (reg (stage r (k + 3)) 0 = 0) = false
    rw [s2.regs, s1.regs, hrax1]; decide
  have s4 := cond8 o s3.dest 4 0x01 false hzf4' b202aed (by decide)
  have st05 : Still r k (k + 5) := (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans s4.still
  have hsp5 : reg (stage r (k + 5)) 4 = sp := by
    rw [s4.regs, s3.regs, s2.regs, s1.regs, s0.other 4 (by decide), hsp]
  have s5 := leave o s4.dest hsp5 (hret.move st05.frame) hlow b202aef
  refine ⟨s5.dest, s5.val, ?_, ?_, Flow.plain (st05.trans s5.still)⟩
  · rw [s5.other 0 (by decide), s4.regs, s3.regs, s2.regs, s1.regs, hrax1]
  · intro j hc j4
    have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [s5.other j j4, s4.regs, s3.regs, s2.regs, s1.regs, s0.other j j0]

private theorem sys_close_validate_le31 (o : Ordinary r) (h : Reached r k root 0x202ac0)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val) :
    let ok := 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128
    Reached r (k + 12) root (if ok then 0x202af0 else 0x202aef) ∧
    reg (stage r (k + 12)) 0 = (if ok then 0 else 0xfffffffffffffff7) ∧
    (∀ j, j ≠ 0 → j ≠ 1 → reg (stage r (k + 12)) j = reg (stage r k) j) ∧
    Still r k (k + 12) := by
  have hfLt := fd.isLt
  have hfdB := fdAddr_bounds slot fd
  have s0 := mov64Imm32Step o h 0x48 0xc0 (by decide) rfl rfl 0xfffffff7#32 b202ac0
  obtain ⟨s1, hf1⟩ := cmp64Imm8Step o s0.dest 0x48 0xfe 0x1f (by decide) rfl rfl b202ac7
  have hja2 : cc (stage r (k + 2)) 7 = false := by
    rw [cc, hf1]; change condHolds 7 (cmpSpec (reg (stage r (k + 1)) 6) 31#64) = false
    rw [s0.other 6 (by decide), hfd, cmpSpec_ja]
    have hn : (num fd.val).toNat = fd.val := by unfold num; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by change ¬ (31 < (num fd.val).toNat); omega)
  have s2 := cond8 o s1.dest 7 0x1d false hja2 b202acb (by decide)
  have s3 := mov32Imm32Step o s2.dest 0xb8 (by unfold MovImmOpcode; decide) 0xffffff7f#32 b202acd
  have hrax4 : lo (stage r (k + 4)) 0 = 0xffffff7f#32 := by
    have hv : reg (stage r (k + 4)) 0 = (0xffffff7f#32).setWidth 64 := s3.val
    unfold lo; rw [hv, lo_of_setWidth64]
  have st04 : Still r k (k + 4) := ((s0.still.trans s1.still).trans s2.still).trans s3.still
  have live4 : LiveTables (r.state (k + 4)).cpu.external := live.flow (P := fun _ => False) (.plain st04)
  have eq4 : (AddrMode.sib 7 (some 6) 2 (.d32 0x308)).addr (stage r (k + 4)) (0x202ad2 + num (2 + 5)) =
      fdAddr slot fd := by
    change reg (stage r (k + 4)) 7 + (reg (stage r (k + 4)) 6 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot fd
    rw [s3.other 7 (by decide), s2.regs, s1.regs, s0.other 7 (by decide), hproc,
      s3.other 6 (by decide), s2.regs, s1.regs, s0.other 6 (by decide), hfd]
    exact fd_sib_addr slot fd
  have s4 := add32MemStep o s3.dest 0 (.sib 7 (some 6) 2 (.d32 0x308)) (by decide) rfl rfl b202ad2 eq4
    (live4.backed (by omega) (by omega))
  have hw4 : memLoad (r.state (k + 4)).cpu.external (fdAddr slot fd) 32 = fdWord (r.state k).cpu.external slot fd :=
    stillMemLoadEq st04 (fdAddr slot fd) 32 (by omega)
  have hrax5 : reg (stage r (k + 5)) 0 = (0xffffff7f#32 + fdWord (r.state k).cpu.external slot fd).setWidth 64 :=
    s4.val.trans (by change (lo (stage r (k + 4)) 0 + memLoad _ _ 32).setWidth 64 = _; rw [hrax4, hw4])
  have s5 := xor32SelfStep o s4.dest 0xc9 rfl rfl b202ad9
  have hrcx6 : reg (stage r (k + 6)) 1 = 0 := s5.val
  obtain ⟨s6, hf6⟩ := cmp16Imm8Step o s5.dest 0xf8 0x80 rfl rfl b202adb
  have hae7 : cc (stage r (k + 7)) 3 =
      decide (1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128) := by
    rw [cc, hf6]
    change condHolds 3 (cmpSpec ((reg (stage r (k + 6)) 0).setWidth 16) ((0x80#8).signExtend 16)) = _
    rw [s5.other 0 (by decide), hrax5, BitVec.setWidth_setWidth (by decide), fd_valid_cond]
    have h16 : (fdWord (r.state k).cpu.external slot fd).setWidth 16 =
        memLoad (r.state k).cpu.external (fdAddr slot fd) 16 := (memLoad16_of_32 _ _).symm
    rw [h16]; rfl
  have s7 := setccStep o s6.dest 3 0xc1 rfl (by decide) _ hae7 b202adf
  have hrcx8 : reg (stage r (k + 8)) 1 =
      if (1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
      then 1 else 0 := by
    have hv : reg (stage r (k + 8)) 1 =
        mergeGPR 8 (if decide (1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128) then 1#8 else 0#8) (reg (stage r (k + 7)) 1) := s7.val
    rw [hv, s6.regs, hrcx6]
    by_cases hok : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128
    · rw [decide_eq_true hok, ite_eq_left hok]; decide
    · rw [decide_eq_false hok, ite_eq_right hok]; decide
  have s8 := lea64Step o s7.dest 0x48 (by decide) 0 (.sib 1 (some 1) 3 .none) (by decide) rfl rfl b202ae2
  have hrax9 : reg (stage r (k + 9)) 0 =
      if (1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
      then 9 else 0 := s8.val.trans (by
    change reg (stage r (k + 8)) 1 + (reg (stage r (k + 8)) 1 <<< 3) + 0 = _
    rw [hrcx8]
    by_cases hok : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128
    · rw [ite_eq_left hok, ite_eq_left hok]; decide
    · rw [ite_eq_right hok, ite_eq_right hok]; decide)
  have s9 := add64Imm8Step o s8.dest 0x48 0xc0 0xf7 (by decide) rfl rfl b202ae6
  have hrax10 : reg (stage r (k + 10)) 0 =
      if (1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128)
      then 0 else 0xfffffffffffffff7 := s9.val.trans (by
    change reg (stage r (k + 9)) 0 + (0xf7#8).signExtend 64 = _
    rw [hrax9]
    by_cases hok : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128
    · rw [ite_eq_left hok, ite_eq_left hok]; decide
    · rw [ite_eq_right hok, ite_eq_right hok]; decide)
  obtain ⟨s10, hzf11, _⟩ := test64SelfStep o s9.dest 0x48 0xc0 (by decide) rfl rfl b202aea
  have hzf11' : cc (stage r (k + 11)) 4 =
      decide (1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128) := by
    rw [hzf11]; change decide (reg (stage r (k + 10)) 0 = 0) = _
    rw [hrax10]
    by_cases hok : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128
    · rw [ite_eq_left hok, decide_eq_true hok]; decide
    · rw [ite_eq_right hok, decide_eq_false hok]; decide
  have s11 := cond8 o s10.dest 4 0x01
    (decide (1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128))
    hzf11' b202aed (by decide)
  have stAll : Still r k (k + 12) :=
    (((st04.trans s4.still).trans (s5.still.trans s6.still)).trans (s7.still.trans s8.still)).trans
      ((s9.still.trans s10.still).trans s11.still)
  refine ⟨?_, ?_, ?_, stAll⟩
  · have hd := s11.dest
    by_cases hok : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128
    · rw [decide_eq_true hok] at hd; rw [ite_eq_left hok]; exact hd
    · rw [decide_eq_false hok] at hd; rw [ite_eq_right hok]; exact hd
  · rw [s11.regs, s10.regs, hrax10]
  · intro j j0 j1
    rw [s11.regs, s10.regs, s9.other j j0, s8.other j j0, s7.other j j1, s6.regs, s5.other j j1,
      s4.other j j0, s3.other j j0, s2.regs, s1.regs, s0.other j j0]

theorem sys_close_ebadf (o : Ordinary r) (h : Reached r k root 0x202ac0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hlow : ret.toNat < 2^32) (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hbad : 31 < (reg (stage r k) 6).toNat ∨
      ∃ fd : Fin 32, reg (stage r k) 6 = num fd.val ∧
        (fdOfile (r.state k).cpu.external slot fd = 0 ∨ 128 < fdOfile (r.state k).cpu.external slot fd)) :
    ∃ l, SyscallResult r k l root ret sp 0xfffffffffffffff7 (fun _ => False) := by
  rcases hbad with hgt | ⟨fd, hfd, hbadFd⟩
  · exact ⟨k + 6, sys_close_validate_gt31 o h hsp hret hlow hgt⟩
  · obtain ⟨hd12, hrax12, hkeep12, st12⟩ := sys_close_validate_le31 o h live hproc hfd
    have hnotOk : ¬ (1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128) := by
      omega
    rw [ite_eq_right hnotOk] at hd12 hrax12
    have s12 := leave o hd12 ((hkeep12 4 (by decide) (by decide)).trans hsp) (hret.move st12.frame) hlow b202aef
    refine ⟨k + 13, s12.dest, s12.val, (s12.other 0 (by decide)).trans hrax12, ?_, Flow.plain (st12.trans s12.still)⟩
    intro j hc j4
    have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (s12.other j j4).trans (hkeep12 j j0 j1)

private structure SysCloseCall (r : KernelRun) (k : Nat) (root ret sp : Word)
    (slot : Fin 16) (fd : Fin 32) (idx : Fin 128) : Prop where
  dest : Reached r (k + 23) root 0x2021e0
  rsp : reg (stage r (k + 23)) 4 = sp - 16
  arg : lo (stage r (k + 23)) 7 = BitVec.ofNat 32 idx.val
  saved : Words (r.state (k + 23)).cpu.external (sp - 16) [0x202b1d, reg (stage r k) 5, ret]
  keepHigh : ∀ j, callee j → j ≠ 4 → j ≠ 5 → reg (stage r (k + 23)) j = reg (stage r k) j
  flow : Flow r k (k + 23) (fun x => StackPart sp x ∨ FdSlotBytes slot fd x)
  fdZero : fdOfile (r.state (k + 23)).cpu.external slot fd = 0 ∧
           fdFlags (r.state (k + 23)).cpu.external slot fd = 0#8

private theorem sys_close_to_call {depth : Nat} (o : Ordinary r) (h : Reached r k root 0x202ac0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 2))
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32} {idx : Fin 128}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : fdOfile (r.state k).cpu.external slot fd = idx.val + 1) :
    SysCloseCall r k root ret sp slot fd idx ∧
    Space (r.state (k + 23)).cpu.external (sp - 16) depth := by
  have hi := idx.isLt
  have hfLt := fd.isLt
  have hfdB := fdAddr_bounds slot fd
  have hflB := fdFlagsAddr_val slot fd
  obtain ⟨hd12, _, hkeep12, st12⟩ := sys_close_validate_le31 o h live hproc hfd
  have hok : 1 ≤ fdOfile (r.state k).cpu.external slot fd ∧ fdOfile (r.state k).cpu.external slot fd ≤ 128 := by omega
  rw [ite_eq_left hok] at hd12
  have s12 := mov32RRStep o hd12 0xf1 rfl b202af0
  have hrcx13 : reg (stage r (k + 13)) 1 = num fd.val := s12.val.trans (by
    change (lo (stage r (k + 12)) 6).setWidth 64 = num fd.val
    unfold lo; rw [hkeep12 6 (by decide) (by decide), hfd]
    apply BitVec.eq_of_toNat_eq; unfold num
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
  have hrdi13 : reg (stage r (k + 13)) 7 = Roles.procAddr slot :=
    (s12.other 7 (by decide)).trans ((hkeep12 7 (by decide) (by decide)).trans hproc)
  have st0_13 : Still r k (k + 13) := st12.trans s12.still
  have live13 : LiveTables (r.state (k + 13)).cpu.external := live.flow (P := fun _ => False) (.plain st0_13)
  have eq13 : (AddrMode.sib 7 (some 1) 2 (.d32 0x308)).addr (stage r (k + 13)) (0x202af2 + num (3 + 5)) =
      fdAddr slot fd := by
    change reg (stage r (k + 13)) 7 + (reg (stage r (k + 13)) 1 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot fd
    rw [hrdi13, hrcx13]; exact fd_sib_addr slot fd
  have s13 := movzwlStep o s12.dest 0 (.sib 7 (some 1) 2 (.d32 0x308)) (by decide) rfl rfl b202af2 eq13
    (live13.backed (by omega) (by omega))
  have hrax14 : lo (stage r (k + 14)) 0 = BitVec.ofNat 32 (idx.val + 1) := by
    have hv : reg (stage r (k + 14)) 0 = (memLoad (r.state (k + 13)).cpu.external (fdAddr slot fd) 16).setWidth 64 := s13.val
    unfold lo; rw [hv, BitVec.setWidth_setWidth (by decide)]
    rw [stillMemLoadEq st0_13 (fdAddr slot fd) 16 (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlt := (memLoad (r.state k).cpu.external (fdAddr slot fd) 16).isLt
    rw [Nat.mod_eq_of_lt (by omega)]; exact hof
  have live14 : LiveTables (r.state (k + 14)).cpu.external := live13.flow (P := fun _ => False) (.plain s13.still)
  have eq14 : (AddrMode.sib 7 (some 1) 2 (.d32 0x308)).addr (stage r (k + 14)) (0x202afa + num (5 + 5)) =
      fdAddr slot fd := by
    change reg (stage r (k + 14)) 7 + (reg (stage r (k + 14)) 1 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot fd
    rw [s13.other 7 (by decide), hrdi13, s13.other 1 (by decide), hrcx13]; exact fd_sib_addr slot fd
  obtain ⟨hr15, hregs15, hflow15, hafter15⟩ := store16ImmStep (P := FdSlotBytes slot fd) o s13.dest
    (.sib 7 (some 1) 2 (.d32 0x308)) (by decide) rfl rfl 0#16 b202afa eq14
    (live14.writable (by omega) (by omega)) (by omega) (fun j hj => by
      simpa [BitVec.add_zero] using fdSlotStoreMask slot fd 0 2 (by decide) j hj)
  have live15 : LiveTables (r.state (k + 15)).cpu.external := live14.flow hflow15
  have eq15 : (AddrMode.sib 7 (some 1) 2 (.d32 0x30a)).addr (stage r (k + 15)) (0x202b04 + num (3 + 5)) =
      fdFlagsAddr slot fd := by
    change reg (stage r (k + 15)) 7 + (reg (stage r (k + 15)) 1 <<< 2) + (0x30a#32).signExtend 64 = fdFlagsAddr slot fd
    rw [hregs15 7, s13.other 7 (by decide), hrdi13, hregs15 1, s13.other 1 (by decide), hrcx13]
    exact fdFlags_sib_addr slot fd
  obtain ⟨hr16, hregs16, hflow16, hafter16⟩ := store8ImmStep (P := FdSlotBytes slot fd) o hr15
    (.sib 7 (some 1) 2 (.d32 0x30a)) (by decide) rfl rfl 0#8 b202b04 eq15
    (live15.writable (by omega) (by omega)) (by omega) (fun j hj => by
      rw [fdFlagsAddr_eq]; exact fdSlotStoreMask slot fd 2 1 (by decide) j hj)
  have hfdZero16 : fdOfile (r.state (k + 16)).cpu.external slot fd = 0 ∧
      fdFlags (r.state (k + 16)).cpu.external slot fd = 0#8 := by
    constructor
    · unfold fdOfile
      rw [memLoad_after_store_disjoint 16 hafter16 (by omega) (by omega) (.inl (by omega))]
      rw [memLoad_after_store_self hafter15 (by omega) (by decide) (by decide)]; rfl
    · unfold fdFlags
      exact memLoad_after_store_self hafter16 (by omega) (by decide) (by decide)
  obtain ⟨s16, hzf17⟩ := test32SelfStep o hr16 0xc0 rfl rfl b202b0c
  have hrax16 : lo (stage r (k + 16)) 0 = BitVec.ofNat 32 (idx.val + 1) := by
    unfold lo; rw [hregs16 0, hregs15 0]; exact hrax14
  have hzf17' : cc (stage r (k + 17)) 4 = false := by
    rw [hzf17]; change decide (lo (stage r (k + 16)) 0 = 0) = false
    rw [hrax16]; exact decide_eq_false (fun e => by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change idx.val + 1 = 0 at this; omega)
  have s17 := cond8 o s16.dest 4 0x11 false hzf17' b202b0e (by decide)
  have fl0_18 : Flow r k (k + 18) (FdSlotBytes slot fd) :=
    (((Flow.plain (st0_13.trans s13.still)).trans hflow15).trans hflow16).trans (.plain (s16.still.trans s17.still))
  have hsp18 : reg (stage r (k + 18)) 4 = sp := by
    rw [s17.regs, s16.regs, hregs16 4, hregs15 4, s13.other 4 (by decide), s12.other 4 (by decide),
      hkeep12 4 (by decide) (by decide), hsp]
  have hrbp18 : reg (stage r (k + 18)) 5 = reg (stage r k) 5 := by
    rw [s17.regs, s16.regs, hregs16 5, hregs15 5, s13.other 5 (by decide), s12.other 5 (by decide),
      hkeep12 5 (by decide) (by decide)]
  have hret18 : Contains (r.state (k + 18)).cpu.external sp ret :=
    flowContains fl0_18 hret fun j hj hfs => by
      have := hret.lo; have := hret.hi; have := small_add (a := sp) (i := j) (by omega)
      unfold FdSlotBytes RangeMask at hfs; omega
  have hsp18Space : Space (r.state (k + 18)).cpu.external sp (depth + 2) := flowSpace fl0_18 hspace
  have stk0 : Stack r (k + 18) (depth + 2) [ret] := ⟨by rw [hsp18]; exact hsp18Space, by rw [hsp18]; exact hret18, True.intro⟩
  have p0 := push o s17.dest rfl stk0.free.fst 0x55 (by unfold PushOpcode; decide) b202b10
  have stk1 := stk0.push p0
  have flP0 : Flow r (k + 18) (k + 19) (StackPart sp) := pushFlow p0 (by rw [hsp18]; exact Nat.le_refl _)
  have le19 : (reg (stage r (k + 19)) 4).toNat ≤ sp.toNat := by
    rw [p0.ptr, hsp18]; exact sub8_le hsp18Space.fst (Nat.le_refl _)
  have p1 := mov64RRStep o p0.dest 0x48 0xe5 (by decide) rfl b202b11
  have stk2 := stk1.still p1.still (p1.other 4 (by decide))
  obtain ⟨p2, _⟩ := dec32Step o p1.dest 0xc8 rfl rfl b202b14
  have stk3 := stk2.still p2.still (p2.other 4 (by decide))
  have hrax21 : lo (stage r (k + 21)) 0 = BitVec.ofNat 32 idx.val := by
    have hv : reg (stage r (k + 21)) 0 = (lo (stage r (k + 20)) 0 - 1).setWidth 64 := p2.val
    unfold lo; rw [hv, lo_of_setWidth64]
    have hlo20 : lo (stage r (k + 20)) 0 = BitVec.ofNat 32 (idx.val + 1) := by
      unfold lo; rw [p1.other 0 (by decide), p0.regs 0 (by decide), s17.regs, s16.regs]; exact hrax16
    rw [hlo20]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : idx.val + 1 < 2^32), Nat.mod_eq_of_lt (by omega : idx.val < 2^32)]
    omega
  have p3 := mov32RRStep o p2.dest 0xc7 rfl b202b16
  have stk4 := stk3.still p3.still (p3.other 4 (by decide))
  have hrdi22 : lo (stage r (k + 22)) 7 = BitVec.ofNat 32 idx.val := by
    have hv : reg (stage r (k + 22)) 7 = (lo (stage r (k + 21)) 0).setWidth 64 := p3.val
    unfold lo; rw [hv, lo_of_setWidth64]; exact hrax21
  have le22 : (reg (stage r (k + 22)) 4).toNat ≤ sp.toNat := by
    rw [p3.other 4 (by decide), p2.other 4 (by decide), p1.other 4 (by decide)]; exact le19
  have p4 := call o p3.dest rfl stk4.free.fst 0xfffff6c3#32 b202b18 (by decide)
  have stk5 := stk4.push p4
  have flP4 : Flow r (k + 22) (k + 23) (StackPart sp) := pushFlow p4 le22
  have flStack : Flow r (k + 18) (k + 23) (StackPart sp) :=
    (flP0.trans (.plain ((p1.still.trans p2.still).trans p3.still))).trans flP4
  have flAll : Flow r k (k + 23) (fun x => StackPart sp x ∨ FdSlotBytes slot fd x) :=
    (fl0_18.allow fun _ => Or.inr).trans (flStack.allow fun _ => Or.inl)
  have hrsp23 : reg (stage r (k + 23)) 4 = sp - 16 := by
    rw [p4.ptr, p3.other 4 (by decide), p2.other 4 (by decide), p1.other 4 (by decide), p0.ptr, hsp18]
    apply BitVec.eq_of_toNat_eq
    have c1 := sub8Bound hsp18Space.fst; have c2 := sub8Bound hsp18Space.rest.fst
    have hlo2 := hsp18Space.rest.fst.lo; have hhi := hret.hi
    rw [sub8_toNat (by omega), sub8_toNat (by omega), sub_word_toNat (by change 16 ≤ sp.toNat; omega)]
    change sp.toNat - 8 - 8 = sp.toNat - 16; omega
  have hsaved23 : Words (r.state (k + 23)).cpu.external (sp - 16) [0x202b1d, reg (stage r k) 5, ret] := by
    have w5 := stk5.words
    rw [hrsp23] at w5
    change Words (r.state (k + 23)).cpu.external (sp - 16)
      [0x202b1d, reg (stage r (k + 18)) 5, ret] at w5
    rw [hrbp18] at w5; exact w5
  have hfdZero23 : fdOfile (r.state (k + 23)).cpu.external slot fd = 0 ∧
      fdFlags (r.state (k + 23)).cpu.external slot fd = 0#8 := by
    have hst := fdReadPreserved_stack flStack slot fd
    have hst16 := fdReadPreserved_still (s16.still.trans s17.still) slot fd
    exact ⟨hst.1.trans (hst16.1.trans hfdZero16.1), hst.2.trans (hst16.2.trans hfdZero16.2)⟩
  refine ⟨⟨p4.dest, hrsp23, ?_, hsaved23, ?_, flAll, hfdZero23⟩, ?_⟩
  · unfold lo; rw [p4.regs 7 (by decide)]; exact hrdi22
  · intro j hc j4 j5
    have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j7 : j ≠ 7 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [p4.regs j j4, p3.other j j7, p2.other j j0, p1.other j j5, p0.regs j j4,
      s17.regs, s16.regs, hregs16 j, hregs15 j, s13.other j j0, s12.other j j1, hkeep12 j j0 j1]
  · have fr := stk5.free; rwa [hrsp23] at fr

private theorem sys_close_epilogue (o : Ordinary r) (h : Reached r k root 0x202b1d)
    {rbp0 : Word} (hrsp : reg (stage r k) 4 = sp - 8)
    (hsaved : Words (r.state k).cpu.external (sp - 8) [rbp0, ret]) (hlow : ret.toNat < 2^32) :
    Reached r (k + 3) root ret ∧
    reg (stage r (k + 3)) 4 = sp + 8 ∧
    reg (stage r (k + 3)) 0 = 0 ∧
    reg (stage r (k + 3)) 5 = rbp0 ∧
    (∀ j, j ≠ 0 → j ≠ 4 → j ≠ 5 → reg (stage r (k + 3)) j = reg (stage r k) j) ∧
    Still r k (k + 3) := by
  have hadd8 : sp - 8 + 8 = sp := BitVec.sub_add_cancel sp 8
  have s0 := xor32SelfStep o h 0xc0 rfl rfl b202b1d
  have s1 := pop o s0.dest ((s0.other 4 (by decide)).trans hrsp) (hsaved.1.move s0.still.frame)
    0x5d (by unfold PopOpcode; decide) (by decide) b202b1f
  have hret2 : Contains (r.state (k + 2)).cpu.external sp ret := by
    have := (hsaved.2.1.move s0.still.frame).move s1.below
    rwa [hadd8] at this
  have s2 := leave o s1.dest (s1.ptr.trans hadd8) hret2 hlow b202b20
  refine ⟨s2.dest, s2.val, ?_, ?_, ?_, (s0.still.trans s1.still).trans s2.still⟩
  · exact (s2.other 0 (by decide)).trans ((s1.regs 0 (by decide) (by decide)).trans s0.val)
  · exact (s2.other 5 (by decide)).trans s1.val
  · intro j j0 j4 j5
    rw [s2.other j j4, s1.regs j j5 j4, s0.other j j0]

theorem sys_close_any {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x202ac0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 2)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32} {idx : Fin 128}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : fdOfile (r.state k).cpu.external slot fd = idx.val + 1)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (hnonPipe : OfilePutNonPipe r root depth) :
    ∃ l,
      SyscallResult r k l root ret sp 0 (FdLifecycleMask sp slot) ∧
      fdOfile (r.state l).cpu.external slot fd = 0 ∧
      fdFlags (r.state l).cpu.external slot fd = 0#8 ∧
      (∀ s' j', (s' ≠ slot ∨ j' ≠ fd) →
        fdOfile (r.state l).cpu.external s' j' = fdOfile (r.state k).cpu.external s' j' ∧
        fdFlags (r.state l).cpu.external s' j' = fdFlags (r.state k).cpu.external s' j') ∧
      PipeIdxValid (r.state l).cpu.external := by
  obtain ⟨sc, hsp23⟩ := sys_close_to_call o h hsp hret hspace live hproc hfd hof
  have c1 := sub8Bound hspace.fst; have c2 := sub8Bound hspace.rest.fst
  have hlo2 := hspace.rest.fst.lo; have hhi := hret.hi
  have hsp16_le : (sp - 16).toNat ≤ sp.toNat := by
    rw [sub_word_toNat (by change 16 ≤ sp.toNat; omega)]; omega
  have hsp16_8 : sp - 16 + 8 = sp - 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, sub_word_toNat (by change 16 ≤ sp.toNat; omega),
      sub_word_toNat (by change 8 ≤ sp.toNat; omega)]
    change (sp.toNat - 16 + 8) % 2^64 = sp.toNat - 8; omega
  have hlive23 : LiveTables (r.state (k + 23)).cpu.external := live.flow sc.flow
  have hpv23 : PipeIdxValid (r.state (k + 23)).cpu.external :=
    pipeIdxValid_after_fdFlow (sc.flow.allow fun _ hx => hx.elim Or.inl (fun h => .inr (fdSlotBytes_toProcFd slot fd h))) hpv
  obtain ⟨m, resPut, hpvM⟩ := ofile_put_any hdepth o sc.dest sc.rsp sc.saved.1 hsp23 (by decide) hlive23 sc.arg hpv23 hnonPipe
  have hspM : reg (stage r m) 4 = sp - 8 := resPut.rsp.trans hsp16_8
  have hsavedM : Words (r.state m).cpu.external (sp - 8) [reg (stage r k) 5, ret] := by
    have wRest := sc.saved.rest
    rw [hsp16_8] at wRest
    have hsp16 : (sp - 16).toNat = sp.toNat - 16 := sub_word_toNat (by change 16 ≤ sp.toNat; omega)
    have hsp8 : (sp - 8).toNat = sp.toNat - 8 := sub_word_toNat (by change 8 ≤ sp.toNat; omega)
    have keepC : ∀ a w, (sp - 16).toNat ≤ a.toNat → Contains (r.state (k + 23)).cpu.external a w →
        Contains (r.state m).cpu.external a w := fun a w hge hc =>
      flowContains resPut.flow hc fun j hj hm => by
        have := hc.hi; have ha := small_add (a := a) (i := j) (by omega)
        exact ofilePutMask_offStackAbove (sp - 16) idx (by omega) (by omega) (by omega) hm
    exact ⟨keepC _ _ (by omega) wRest.1, keepC (sp - 8 + 8) ret (by rwa [BitVec.sub_add_cancel]) wRest.2.1, True.intro⟩
  obtain ⟨hrEnd, hrspEnd, hraxEnd, hrbpEnd, hkeepEnd, stEnd⟩ :=
    sys_close_epilogue o resPut.dest hspM hsavedM hlow
  have flPre : Flow r k (k + 23) (FdLifecycleMask sp slot) :=
    sc.flow.allow fun _ hx => hx.elim Or.inl (fun h => .inr (.inl (fdSlotBytes_toProcFd slot fd h)))
  have flPut : Flow r (k + 23) m (FdLifecycleMask sp slot) :=
    resPut.flow.allow fun _ => fdLifecycleMask_of_ofilePut hsp16_le slot idx
  have flAll : Flow r k (m + 3) (FdLifecycleMask sp slot) := (flPre.trans flPut).trans (.plain stEnd)
  have hfdPut := fdReadPreserved_ofilePut resPut.flow slot fd
  have hfdEnd := fdReadPreserved_still stEnd slot fd
  refine ⟨m + 3, ⟨hrEnd, hrspEnd, hraxEnd, ?_, flAll⟩,
    hfdEnd.1.trans (hfdPut.1.trans sc.fdZero.1),
    hfdEnd.2.trans (hfdPut.2.trans sc.fdZero.2), ?_, ?_⟩
  · intro j hc j4
    by_cases j5 : j = 5
    · subst j; exact hrbpEnd
    have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hkeepEnd j j0 j4 j5, resPut.callee j hc j4, sc.keepHigh j hc j4 j5]
  · intro s' j' hne
    have hne' : slot ≠ s' ∨ fd ≠ j' := hne.elim (fun h => .inl h.symm) (fun h => .inr h.symm)
    have hfd := fdAddr_bounds slot fd
    have h1 := fdReadPreserved_of_flow (s := s') (j := j') sc.flow (fun b hb h => by
      rcases h with hs | hfs
      · have hfd' := fdAddr_bounds s' j'; have ha := small_add (a := fdAddr s' j') (i := b) (by omega)
        have := hs.1; omega
      · have hfd' := fdAddr_bounds s' j'; have hd := fdAddr_disjoint hne'
        have ha := small_add (a := fdAddr s' j') (i := b) (by omega)
        unfold FdSlotBytes RangeMask at hfs; omega)
    have h2 := fdReadPreserved_ofilePut resPut.flow s' j'
    have h3 := fdReadPreserved_still stEnd s' j'
    exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩
  · exact pipeIdxValid_after_fdFlow (sp := sp) (slot := slot) (Flow.plain stEnd) hpvM

theorem sys_close_pipe_w (o : Ordinary r) (h : Reached r k root 0x202ac0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp 5) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32} {idx : Fin 128} {p : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : fdOfile (r.state k).cpu.external slot fd = idx.val + 1)
    (hone : ofileRefs (r.state k).cpu.external idx = 1#32)
    (hkind : ofileKind (r.state k).cpu.external idx = 4#32)
    (hp : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 p.val) :
    let m0 := (r.state k).cpu.external
    let l := k + 23 + pipeWSteps (pipeReaders m0 p) (pipeWriters m0 p) + 3
    let m' := (r.state l).cpu.external
    SyscallResult r k l root ret sp 0 (SysClosePipeMask sp slot fd idx p) ∧
    fdOfile m' slot fd = 0 ∧
    fdFlags m' slot fd = 0#8 ∧
    ofileRefs m' idx = 0#32 ∧
    ofileKind m' idx = 0#32 ∧
    pipeReaders m' p = pipeReaders m0 p ∧
    pipeWriters m' p = pipeWriters m0 p - 1 ∧
    (if pipeWriters m0 p - 1 = 0#32 ∧ pipeReaders m0 p = 0#32 then
      pipeUsed m' p = 0#32 ∧ pipeHead m' p = 0#32 ∧ pipeCount m' p = 0#32
     else
      pipeUsed m' p = pipeUsed m0 p ∧ pipeHead m' p = pipeHead m0 p ∧ pipeCount m' p = pipeCount m0 p) ∧
    (∀ e : Harness.Pipe, bootPipe e ≠ p → ∀ j, k ≤ j → j < l → Stationary r j e) := by
  obtain ⟨sc, hsp23⟩ := sys_close_to_call (depth := 3) o h hsp hret hspace live hproc hfd hof
  have hb := ofileAddr_bounds idx
  have hpb := pipeAddr_bounds p
  have hfdB := fdAddr_bounds slot fd
  have c1 := sub8Bound hspace.fst; have c2 := sub8Bound hspace.rest.fst
  have hlo2 := hspace.rest.fst.lo; have hhi := hret.hi
  have hsp16_le : (sp - 16).toNat ≤ sp.toNat := by
    rw [sub_word_toNat (by change 16 ≤ sp.toNat; omega)]; omega
  have hsp16_8 : sp - 16 + 8 = sp - 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, sub_word_toNat (by change 16 ≤ sp.toNat; omega),
      sub_word_toNat (by change 8 ≤ sp.toNat; omega)]
    change (sp.toNat - 16 + 8) % 2^64 = sp.toNat - 8; omega
  have keepOfile : ∀ off, off + 4 ≤ 24 →
      memLoad (r.state (k + 23)).cpu.external (ofileAddr idx + BitVec.ofNat 64 off) 32 =
      memLoad (r.state k).cpu.external (ofileAddr idx + BitVec.ofNat 64 off) 32 := fun off ho =>
    flowMemLoadEq sc.flow (ofileAddr idx + BitVec.ofNat 64 off) 32
      (by rw [small_add (by omega)]; omega) (fun b hb' hx => by
        have h1 := small_add (a := ofileAddr idx) (i := off) (by omega)
        have h2 := small_add (a := ofileAddr idx + BitVec.ofNat 64 off) (i := b) (by omega)
        rcases hx with hs | hfs
        · have := hs.1; omega
        · unfold FdSlotBytes RangeMask at hfs; omega)
  have keepPipe : ∀ off, off + 4 ≤ 4120 →
      memLoad (r.state (k + 23)).cpu.external (pipeAddr p + BitVec.ofNat 64 off) 32 =
      memLoad (r.state k).cpu.external (pipeAddr p + BitVec.ofNat 64 off) 32 := fun off ho =>
    flowMemLoadEq sc.flow (pipeAddr p + BitVec.ofNat 64 off) 32
      (by rw [small_add (by omega)]; omega) (fun b hb' hx => by
        have h1 := small_add (a := pipeAddr p) (i := off) (by omega)
        have h2 := small_add (a := pipeAddr p + BitVec.ofNat 64 off) (i := b) (by omega)
        rcases hx with hs | hfs
        · have := hs.1; omega
        · unfold FdSlotBytes RangeMask at hfs; omega)
  have hone23 : ofileRefs (r.state (k + 23)).cpu.external idx = 1#32 := by
    have := keepOfile 0 (by decide); rw [BitVec.add_zero] at this; exact this.trans hone
  have hkind23 : ofileKind (r.state (k + 23)).cpu.external idx = 4#32 := (keepOfile 4 (by decide)).trans hkind
  have hp23 : ofileIdx (r.state (k + 23)).cpu.external idx = BitVec.ofNat 32 p.val := (keepOfile 8 (by decide)).trans hp
  have hrd23 : pipeReaders (r.state (k + 23)).cpu.external p = pipeReaders (r.state k).cpu.external p := keepPipe 4 (by decide)
  have hwr23 : pipeWriters (r.state (k + 23)).cpu.external p = pipeWriters (r.state k).cpu.external p := keepPipe 8 (by decide)
  have hus23 : pipeUsed (r.state (k + 23)).cpu.external p = pipeUsed (r.state k).cpu.external p := by
    have := keepPipe 0 (by decide); rwa [BitVec.add_zero] at this
  have hhd23 : pipeHead (r.state (k + 23)).cpu.external p = pipeHead (r.state k).cpu.external p := keepPipe 12 (by decide)
  have hct23 : pipeCount (r.state (k + 23)).cpu.external p = pipeCount (r.state k).cpu.external p := keepPipe 16 (by decide)
  obtain ⟨resPut, hrPut, hkPut, hrdPut, hwrPut, hretirePut, _⟩ :=
    ofile_put_pipe_w o sc.dest sc.rsp sc.saved.1 hsp23 (by decide) (live.flow sc.flow) sc.arg hone23 hkind23 hp23
  rw [hrd23, hwr23] at resPut hrPut hkPut hrdPut hwrPut hretirePut
  rw [hus23, hhd23, hct23] at hretirePut
  let m := k + 23 + pipeWSteps (pipeReaders (r.state k).cpu.external p) (pipeWriters (r.state k).cpu.external p)
  have hsavedM : Words (r.state m).cpu.external (sp - 8) [reg (stage r k) 5, ret] := by
    have wRest := sc.saved.rest; rw [hsp16_8] at wRest
    have hsp16 : (sp - 16).toNat = sp.toNat - 16 := sub_word_toNat (by change 16 ≤ sp.toNat; omega)
    have hsp8 : (sp - 8).toNat = sp.toNat - 8 := sub_word_toNat (by change 8 ≤ sp.toNat; omega)
    have keepC : ∀ a w, (sp - 16).toNat ≤ a.toNat → Contains (r.state (k + 23)).cpu.external a w →
        Contains (r.state m).cpu.external a w := fun a w hge hc =>
      flowContains resPut.flow hc fun j hj hm => by
        have := hc.hi; have ha := small_add (a := a) (i := j) (by omega)
        exact ofilePutMask_offStackAbove (sp - 16) idx (by omega) (by omega) (by omega) (ofilePutPipeMask_toGeneral _ _ _ hm)
    exact ⟨keepC _ _ (by omega) wRest.1, keepC (sp - 8 + 8) ret (by rwa [BitVec.sub_add_cancel]) wRest.2.1, True.intro⟩
  obtain ⟨hrEnd, hrspEnd, hraxEnd, hrbpEnd, hkeepEnd, stEnd⟩ :=
    sys_close_epilogue o resPut.dest (resPut.rsp.trans hsp16_8) hsavedM hlow
  have flPre : Flow r k (k + 23) (SysClosePipeMask sp slot fd idx p) :=
    sc.flow.allow fun _ hx => hx.elim Or.inl (.inr ∘ Or.inl)
  have flPut : Flow r (k + 23) m (SysClosePipeMask sp slot fd idx p) :=
    resPut.flow.allow fun _ hx => hx.elim (fun hs => .inl ⟨hs.1, Nat.lt_of_lt_of_le hs.2 hsp16_le⟩)
      (fun h => h.elim (.inr ∘ .inr ∘ Or.inl) (.inr ∘ .inr ∘ Or.inr))
  have flAll : Flow r k (m + 3) (SysClosePipeMask sp slot fd idx p) := (flPre.trans flPut).trans (.plain stEnd)
  have hfdPut := fdReadPreserved_ofilePut (resPut.flow.allow fun _ => ofilePutPipeMask_toGeneral _ _ _) slot fd
  have hfdEnd := fdReadPreserved_still stEnd slot fd
  dsimp only
  refine ⟨⟨hrEnd, hrspEnd, hraxEnd, ?_, flAll⟩,
    hfdEnd.1.trans (hfdPut.1.trans sc.fdZero.1),
    hfdEnd.2.trans (hfdPut.2.trans sc.fdZero.2),
    (stillMemLoadEq stEnd (ofileAddr idx) 32 (by omega)).trans hrPut,
    (stillMemLoadEq stEnd (ofileAddr idx + 4) 32 (by rw [ofile4_toNat]; omega)).trans hkPut,
    (stillMemLoadEq stEnd (pipeAddr p + 4) 32 (by rw [pipe4_toNat]; omega)).trans hrdPut,
    (stillMemLoadEq stEnd (pipeAddr p + 8) 32 (by rw [pipe8_toNat]; omega)).trans hwrPut,
    ?_, fun e hne => flowStationary flAll e (fun _ h1 h2 => sysClosePipeMask_offOtherPipe sp slot fd idx e hne h1 h2)⟩
  · intro j hc j4
    by_cases j5 : j = 5
    · subst j; exact hrbpEnd
    have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hkeepEnd j j0 j4 j5, resPut.callee j hc j4, sc.keepHigh j hc j4 j5]
  · by_cases hboth : pipeWriters (r.state k).cpu.external p - 1 = 0#32 ∧ pipeReaders (r.state k).cpu.external p = 0#32
    · rw [ite_eq_left hboth] at hretirePut ⊢
      exact ⟨(stillMemLoadEq stEnd (pipeAddr p) 32 (by omega)).trans hretirePut.1,
        (stillMemLoadEq stEnd (pipeAddr p + 12) 32 (by rw [pipe12_toNat]; omega)).trans hretirePut.2.1,
        (stillMemLoadEq stEnd (pipeAddr p + 16) 32 (by rw [pipe16_toNat]; omega)).trans hretirePut.2.2⟩
    · rw [ite_eq_right hboth] at hretirePut ⊢
      exact ⟨(stillMemLoadEq stEnd (pipeAddr p) 32 (by omega)).trans hretirePut.1,
        (stillMemLoadEq stEnd (pipeAddr p + 12) 32 (by rw [pipe12_toNat]; omega)).trans hretirePut.2.1,
        (stillMemLoadEq stEnd (pipeAddr p + 16) 32 (by rw [pipe16_toNat]; omega)).trans hretirePut.2.2⟩

private theorem b2022c0 : Slice 0x2022c0 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b2022c1 : Slice 0x2022c1 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b2022c4 : Slice 0x2022c4 [0x41, 0x56] := by constructor; decide; decide; kernel_rfl
private theorem b2022c6 : Slice 0x2022c6 [0x53] := by constructor; decide; decide; kernel_rfl
private theorem b2022c7 : Slice 0x2022c7 [0x48, 0x89, 0xfb] := by constructor; decide; decide; kernel_rfl
private theorem b2022ca : Slice 0x2022ca [0x45, 0x31, 0xf6] := by constructor; decide; decide; kernel_rfl
private theorem b2022cd : Slice 0x2022cd [0xeb, 0x0a] := by constructor; decide; decide; kernel_rfl
private theorem b2022d0 : Slice 0x2022d0 [0x49, 0xff, 0xc6] := by constructor; decide; decide; kernel_rfl
private theorem b2022d3 : Slice 0x2022d3 [0x49, 0x83, 0xfe, 0x20] := by constructor; decide; decide; kernel_rfl
private theorem b2022d7 : Slice 0x2022d7 [0x74, 0x2a] := by constructor; decide; decide; kernel_rfl
private theorem b2022d9 : Slice 0x2022d9 [0x42, 0x0f, 0xb7, 0xbc, 0xb3, 0x08, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2022e2 : Slice 0x2022e2 [0x66, 0x42, 0xc7, 0x84, 0xb3, 0x08, 0x03, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2022ed : Slice 0x2022ed [0x42, 0xc6, 0x84, 0xb3, 0x0a, 0x03, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2022f6 : Slice 0x2022f6 [0x85, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b2022f8 : Slice 0x2022f8 [0x74, 0xd6] := by constructor; decide; decide; kernel_rfl
private theorem b2022fa : Slice 0x2022fa [0xff, 0xcf] := by constructor; decide; decide; kernel_rfl
private theorem b2022fc : Slice 0x2022fc [0xe8, 0xdf, 0xfe, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202301 : Slice 0x202301 [0xeb, 0xcd] := by constructor; decide; decide; kernel_rfl
private theorem b202303 : Slice 0x202303 [0x5b] := by constructor; decide; decide; kernel_rfl
private theorem b202304 : Slice 0x202304 [0x41, 0x5e] := by constructor; decide; decide; kernel_rfl
private theorem b202306 : Slice 0x202306 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b202307 : Slice 0x202307 [0xc3] := by constructor; decide; decide; kernel_rfl

private theorem keepSaved4 {u1 u2 : Nat} {w0 w1 w2 w3 : Word}
    (fl : Flow r u1 u2 P)
    (off : ∀ a : Word, (sp - 24).toNat ≤ a.toNat → a.toNat < 0x1600000 → ¬ P a)
    (w : Words (r.state u1).cpu.external (sp - 24) [w0, w1, w2, w3])
    (hlo : 0x1200000 + 24 ≤ sp.toNat) (hhi : sp.toNat + 8 ≤ 0x1600000) :
    Words (r.state u2).cpu.external (sp - 24) [w0, w1, w2, w3] := by
  have keepC : ∀ a v, (sp - 24).toNat ≤ a.toNat → Contains (r.state u1).cpu.external a v →
      Contains (r.state u2).cpu.external a v := fun a v hge hc =>
    flowContains fl hc fun j hj hm => by
      have := hc.hi; have ha := small_add (a := a) (i := j) (by omega)
      exact off _ (by omega) (by omega) hm
  have h24 : (sp - 24).toNat = sp.toNat - 24 := sub_word_toNat (by change 24 ≤ sp.toNat; omega)
  have h16 : (sp - 24 + 8).toNat = sp.toNat - 16 := by
    rw [BitVec.toNat_add, h24]; change (sp.toNat - 24 + 8) % 2^64 = sp.toNat - 16; omega
  have h8 : (sp - 24 + 8 + 8).toNat = sp.toNat - 8 := by
    rw [BitVec.toNat_add, h16]; change (sp.toNat - 16 + 8) % 2^64 = sp.toNat - 8; omega
  have h0 : (sp - 24 + 8 + 8 + 8).toNat = sp.toNat := by
    rw [BitVec.toNat_add, h8]; change (sp.toNat - 8 + 8) % 2^64 = sp.toNat; omega
  exact ⟨keepC _ _ (Nat.le_refl _) w.1,
    keepC _ _ (by omega) w.2.1,
    keepC _ _ (by omega) w.2.2.1,
    keepC _ _ (by omega) w.2.2.2.1, True.intro⟩

private theorem sp_sub24_steps (hlo : 0x1200000 + 24 ≤ sp.toNat) (hhi : sp.toNat + 8 ≤ 0x1600000) :
    sp - 24 + 8 = sp - 16 ∧ sp - 16 + 8 = sp - 8 ∧ sp - 8 + 8 = sp := by
  have h24 : (sp - 24).toNat = sp.toNat - 24 := sub_word_toNat (by change 24 ≤ sp.toNat; omega)
  have h16 : (sp - 16).toNat = sp.toNat - 16 := sub_word_toNat (by change 16 ≤ sp.toNat; omega)
  have h8 : (sp - 8).toNat = sp.toNat - 8 := sub_word_toNat (by change 8 ≤ sp.toNat; omega)
  refine ⟨?_, ?_, BitVec.sub_add_cancel sp 8⟩
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h24, h16]
    change (sp.toNat - 24 + 8) % 2^64 = sp.toNat - 16; omega
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h16, h8]
    change (sp.toNat - 16 + 8) % 2^64 = sp.toNat - 8; omega

private theorem fd_close_all_iter {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x2022d9)
    {slot : Fin 16} {fd : Fin 32} {rbx0 r14_0 rbp0 : Word}
    (hrbx : reg (stage r k) 3 = Roles.procAddr slot)
    (hr14 : reg (stage r k) 14 = num fd.val)
    (hrsp : reg (stage r k) 4 = sp - 24)
    (hsp_lo : 0x1200000 + 32 ≤ sp.toNat) (hsp_hi : sp.toNat + 8 ≤ 0x1600000)
    (hspace : Space (r.state k).cpu.external (sp - 24) (depth + 1))
    (hsaved : Words (r.state k).cpu.external (sp - 24) [rbx0, r14_0, rbp0, ret])
    (live : LiveTables (r.state k).cpu.external)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (hnonPipe : OfilePutNonPipe r root depth) :
    ∃ l,
      Reached r l root 0x2022d0 ∧
      reg (stage r l) 3 = Roles.procAddr slot ∧
      reg (stage r l) 14 = num fd.val ∧
      reg (stage r l) 4 = sp - 24 ∧
      (∀ j, callee j → j ≠ 3 → j ≠ 4 → j ≠ 14 → reg (stage r l) j = reg (stage r k) j) ∧
      Space (r.state l).cpu.external (sp - 24) (depth + 1) ∧
      Words (r.state l).cpu.external (sp - 24) [rbx0, r14_0, rbp0, ret] ∧
      Flow r k l (FdLifecycleMask (sp - 24) slot) ∧
      fdOfile (r.state l).cpu.external slot fd = 0 ∧
      fdFlags (r.state l).cpu.external slot fd = 0#8 ∧
      (∀ j' : Fin 32, j' ≠ fd →
        fdOfile (r.state l).cpu.external slot j' = fdOfile (r.state k).cpu.external slot j' ∧
        fdFlags (r.state l).cpu.external slot j' = fdFlags (r.state k).cpu.external slot j') ∧
      PipeIdxValid (r.state l).cpu.external := by
  have hfdB := fdAddr_bounds slot fd
  have hflB := fdFlagsAddr_val slot fd
  have hsp24 : (sp - 24).toNat = sp.toNat - 24 := sub_word_toNat (by change 24 ≤ sp.toNat; omega)
  have eq0 : (AddrMode.sib 3 (some 14) 2 (.d32 0x308)).addr (stage r k) (0x2022d9 + num (4 + 5)) = fdAddr slot fd := by
    change reg (stage r k) 3 + (reg (stage r k) 14 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot fd
    rw [hrbx, hr14]; exact fd_sib_addr slot fd
  have s0 := movzwlRexStep o h 0x42 (by decide) 7 (.sib 3 (some 14) 2 (.d32 0x308)) (by decide) rfl rfl b2022d9 eq0
    (live.backed (by omega) (by omega))
  have hrdi1 : lo (stage r (k + 1)) 7 = (memLoad (r.state k).cpu.external (fdAddr slot fd) 16).setWidth 32 := by
    have hv : reg (stage r (k + 1)) 7 = (memLoad (r.state k).cpu.external (fdAddr slot fd) 16).setWidth 64 := s0.val
    unfold lo; rw [hv, BitVec.setWidth_setWidth (by decide)]
  have live1 : LiveTables (r.state (k + 1)).cpu.external := live.flow (P := fun _ => False) (.plain s0.still)
  have eq1 : (AddrMode.sib 3 (some 14) 2 (.d32 0x308)).addr (stage r (k + 1)) (0x2022e2 + num (6 + 5)) = fdAddr slot fd := by
    change reg (stage r (k + 1)) 3 + (reg (stage r (k + 1)) 14 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot fd
    rw [s0.other 3 (by decide), hrbx, s0.other 14 (by decide), hr14]; exact fd_sib_addr slot fd
  obtain ⟨hr2, hregs2, hflow2, hafter2⟩ := store16ImmRexStep (P := FdSlotBytes slot fd) o s0.dest
    0x42 (by decide) (.sib 3 (some 14) 2 (.d32 0x308)) (by decide) rfl rfl 0#16 b2022e2 eq1
    (live1.writable (by omega) (by omega)) (by omega) (fun j hj => by
      simpa [BitVec.add_zero] using fdSlotStoreMask slot fd 0 2 (by decide) j hj)
  have live2 : LiveTables (r.state (k + 2)).cpu.external := live1.flow hflow2
  have eq2 : (AddrMode.sib 3 (some 14) 2 (.d32 0x30a)).addr (stage r (k + 2)) (0x2022ed + num (4 + 5)) = fdFlagsAddr slot fd := by
    change reg (stage r (k + 2)) 3 + (reg (stage r (k + 2)) 14 <<< 2) + (0x30a#32).signExtend 64 = fdFlagsAddr slot fd
    rw [hregs2 3, s0.other 3 (by decide), hrbx, hregs2 14, s0.other 14 (by decide), hr14]
    exact fdFlags_sib_addr slot fd
  obtain ⟨hr3, hregs3, hflow3, hafter3⟩ := store8ImmRexStep (P := FdSlotBytes slot fd) o hr2
    0x42 (by decide) (.sib 3 (some 14) 2 (.d32 0x30a)) (by decide) rfl rfl 0#8 b2022ed eq2
    (live2.writable (by omega) (by omega)) (by omega) (fun j hj => by
      rw [fdFlagsAddr_eq]; exact fdSlotStoreMask slot fd 2 1 (by decide) j hj)
  have hfdZero3 : fdOfile (r.state (k + 3)).cpu.external slot fd = 0 ∧
      fdFlags (r.state (k + 3)).cpu.external slot fd = 0#8 := by
    constructor
    · unfold fdOfile
      rw [memLoad_after_store_disjoint 16 hafter3 (by omega) (by omega) (.inl (by omega))]
      rw [memLoad_after_store_self hafter2 (by omega) (by decide) (by decide)]; rfl
    · unfold fdFlags
      exact memLoad_after_store_self hafter3 (by omega) (by decide) (by decide)
  obtain ⟨s3, hzf4⟩ := test32SelfStep o hr3 0xff rfl rfl b2022f6
  have hrdi3 : lo (stage r (k + 3)) 7 = (memLoad (r.state k).cpu.external (fdAddr slot fd) 16).setWidth 32 := by
    unfold lo; rw [hregs3 7, hregs2 7]; exact hrdi1
  have hzf4' : cc (stage r (k + 4)) 4 = decide (fdOfile (r.state k).cpu.external slot fd = 0) := by
    rw [hzf4]; change decide (lo (stage r (k + 3)) 7 = 0#32) = _
    rw [hrdi3]; unfold fdOfile
    have hlt := (memLoad (r.state k).cpu.external (fdAddr slot fd) 16).isLt
    by_cases hz : (memLoad (r.state k).cpu.external (fdAddr slot fd) 16).toNat = 0
    · rw [decide_eq_true hz, decide_eq_true]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hz]; rfl
    · rw [decide_eq_false hz, decide_eq_false]
      intro e; apply hz
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at this; exact this
  have s4 := cond8 o s3.dest 4 0xd6 (decide (fdOfile (r.state k).cpu.external slot fd = 0)) hzf4' b2022f8 (by decide)
  have fl05 : Flow r k (k + 5) (FdSlotBytes slot fd) :=
    (((Flow.plain s0.still).trans hflow2).trans hflow3).trans (.plain (s3.still.trans s4.still))
  have fl05_gen : Flow r k (k + 5) (FdLifecycleMask (sp - 24) slot) :=
    fl05.allow fun _ h => .inr (.inl (fdSlotBytes_toProcFd slot fd h))
  have hfdZero5 : fdOfile (r.state (k + 5)).cpu.external slot fd = 0 ∧
      fdFlags (r.state (k + 5)).cpu.external slot fd = 0#8 := by
    have hs := fdReadPreserved_still (s3.still.trans s4.still) slot fd
    exact ⟨hs.1.trans hfdZero3.1, hs.2.trans hfdZero3.2⟩
  have hsaved5 : Words (r.state (k + 5)).cpu.external (sp - 24) [rbx0, r14_0, rbp0, ret] :=
    keepSaved4 fl05_gen (fun _ hge hlt => fdLifecycleMask_offStackAbove (sp - 24) slot hge hlt (by omega))
      hsaved (by omega) hsp_hi
  have hpv5 : PipeIdxValid (r.state (k + 5)).cpu.external :=
    pipeIdxValid_after_fdFlow (sp := sp - 24) (fl05.allow fun _ h => .inr (fdSlotBytes_toProcFd slot fd h)) hpv
  by_cases hz : fdOfile (r.state k).cpu.external slot fd = 0
  · have hd5 : Reached r (k + 5) root 0x2022d0 := by
      have := s4.dest; rw [decide_eq_true hz] at this; exact this
    refine ⟨k + 5, hd5,
      by rw [s4.regs, s3.regs, hregs3 3, hregs2 3, s0.other 3 (by decide), hrbx],
      by rw [s4.regs, s3.regs, hregs3 14, hregs2 14, s0.other 14 (by decide), hr14],
      by rw [s4.regs, s3.regs, hregs3 4, hregs2 4, s0.other 4 (by decide), hrsp],
      fun j hc _ _ _ => by
        have j7 : j ≠ 7 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [s4.regs, s3.regs, hregs3 j, hregs2 j, s0.other j j7],
      flowSpace fl05 hspace, hsaved5, fl05_gen, hfdZero5.1, hfdZero5.2,
      fun j' hne => fdReadPreserved_otherFd (.inr hne.symm) fl05, hpv5⟩
  · have hd5 : Reached r (k + 5) root 0x2022fa := by
      have := s4.dest; rw [decide_eq_false hz] at this; exact this
    have hle128 : fdOfile (r.state k).cpu.external slot fd ≤ 128 := hvalid fd
    let idx : Fin 128 := ⟨fdOfile (r.state k).cpu.external slot fd - 1, by omega⟩
    obtain ⟨s5, _⟩ := dec32Step o hd5 0xcf rfl rfl b2022fa
    have hrdi6 : lo (stage r (k + 6)) 7 = BitVec.ofNat 32 idx.val := by
      have hv : reg (stage r (k + 6)) 7 = (lo (stage r (k + 5)) 7 - 1).setWidth 64 := s5.val
      unfold lo; rw [hv, lo_of_setWidth64]
      have hlo5 : lo (stage r (k + 5)) 7 = (memLoad (r.state k).cpu.external (fdAddr slot fd) 16).setWidth 32 := by
        unfold lo; rw [s4.regs, s3.regs]; exact hrdi3
      rw [hlo5]; apply BitVec.eq_of_toNat_eq
      have hlt := (memLoad (r.state k).cpu.external (fdAddr slot fd) 16).isLt
      rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : (memLoad (r.state k).cpu.external (fdAddr slot fd) 16).toNat < 2^32),
        Nat.mod_eq_of_lt (by omega : idx.val < 2^32)]
      change (2^32 - 1 + fdOfile (r.state k).cpu.external slot fd) % 2^32 =
        fdOfile (r.state k).cpu.external slot fd - 1
      omega
    have hsp6 : reg (stage r (k + 6)) 4 = sp - 24 := by
      rw [s5.other 4 (by decide), s4.regs, s3.regs, hregs3 4, hregs2 4, s0.other 4 (by decide), hrsp]
    have hsp6Space : Space (r.state (k + 6)).cpu.external (sp - 24) (depth + 1) :=
      flowSpace (fl05.trans (.plain s5.still)) hspace
    have p6 := call o s5.dest (by rw [hsp6]) hsp6Space.fst 0xfffffedf#32 b2022fc (by decide)
    have hsp7 : reg (stage r (k + 7)) 4 = sp - 24 - 8 := p6.ptr
    have hret7 : Contains (r.state (k + 7)).cpu.external (sp - 24 - 8) 0x202301 :=
      ⟨p6.keep hsp6Space.fst, p6.top⟩
    have hsp7Space : Space (r.state (k + 7)).cpu.external (sp - 24 - 8) depth :=
      hsp6Space.rest.move fun _ c => p6.keep c
    have flP6 : Flow r (k + 6) (k + 7) (StackPart (sp - 24)) := Flow.push p6 (by rw [sub8_toNat (by omega)]; omega)
    have fl07 : Flow r k (k + 7) (FdLifecycleMask (sp - 24) slot) :=
      (fl05_gen.trans (.plain s5.still)).trans (flP6.allow fun _ => Or.inl)
    have hsp32_le : (sp - 24 - 8).toNat ≤ (sp - 24).toNat := by
      rw [sub8_toNat (by omega)]; omega
    have harg7 : lo (stage r (k + 7)) 7 = BitVec.ofNat 32 idx.val := by
      unfold lo; rw [p6.regs 7 (by decide)]; exact hrdi6
    have hpv7 : PipeIdxValid (r.state (k + 7)).cpu.external :=
      pipeIdxValid_after_fdFlow (sp := sp - 24) (slot := slot)
        (((Flow.plain (P := StackPart (sp - 24)) s5.still).trans flP6).allow fun _ => Or.inl) hpv5
    obtain ⟨m, resPut, hpvM⟩ := ofile_put_any hdepth o p6.dest hsp7 hret7 hsp7Space (by decide)
      (live.flow fl07) harg7 hpv7 hnonPipe
    have sM := jump8 o resPut.dest 0xcd b202301 (by decide)
    have flPut : Flow r (k + 7) m (FdLifecycleMask (sp - 24) slot) :=
      resPut.flow.allow fun _ => fdLifecycleMask_of_ofilePut hsp32_le slot idx
    have flAll : Flow r k (m + 1) (FdLifecycleMask (sp - 24) slot) :=
      (fl07.trans flPut).trans (.plain sM.still)
    have hfdPost : ∀ s' j',
        fdOfile (r.state (m + 1)).cpu.external s' j' = fdOfile (r.state (k + 5)).cpu.external s' j' ∧
        fdFlags (r.state (m + 1)).cpu.external s' j' = fdFlags (r.state (k + 5)).cpu.external s' j' := by
      intro s' j'
      have h1 := fdReadPreserved_stack ((Flow.plain s5.still).trans flP6) s' j'
      have h2 := fdReadPreserved_ofilePut resPut.flow s' j'
      have h3 := fdReadPreserved_still sM.still s' j'
      exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩
    refine ⟨m + 1, sM.dest,
      by rw [sM.regs, resPut.callee 3 (by unfold callee; decide) (by decide), p6.regs 3 (by decide),
            s5.other 3 (by decide), s4.regs, s3.regs, hregs3 3, hregs2 3, s0.other 3 (by decide), hrbx],
      by rw [sM.regs, resPut.callee 14 (by unfold callee; decide) (by decide), p6.regs 14 (by decide),
            s5.other 14 (by decide), s4.regs, s3.regs, hregs3 14, hregs2 14, s0.other 14 (by decide), hr14],
      by rw [sM.regs, resPut.rsp, BitVec.sub_add_cancel],
      fun j hc _ j4 _ => by
        have j7 : j ≠ 7 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [sM.regs, resPut.callee j hc j4, p6.regs j j4, s5.other j j7, s4.regs, s3.regs, hregs3 j, hregs2 j, s0.other j j7],
      flowSpace flAll hspace,
      keepSaved4 flAll (fun _ hge hlt => fdLifecycleMask_offStackAbove (sp - 24) slot hge hlt (by omega))
        hsaved (by omega) hsp_hi,
      flAll,
      (hfdPost slot fd).1.trans hfdZero5.1, (hfdPost slot fd).2.trans hfdZero5.2,
      fun j' hne => by
        have h1 := fdReadPreserved_otherFd (s2 := slot) (f2 := j') (.inr hne.symm) fl05
        exact ⟨(hfdPost slot j').1.trans h1.1, (hfdPost slot j').2.trans h1.2⟩,
      pipeIdxValid_after_fdFlow (sp := sp - 24) (slot := slot) (Flow.plain sM.still) hpvM⟩

private theorem fd_close_all_loop {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) {slot : Fin 16} {rbx0 r14_0 rbp0 : Word}
    (hsp_lo : 0x1200000 + 32 ≤ sp.toNat) (hsp_hi : sp.toNat + 8 ≤ 0x1600000)
    (hnonPipe : OfilePutNonPipe r root depth) :
    ∀ (n i : Nat) (_hi : i + (n + 1) = 32) (k : Nat),
      Reached r k root 0x2022d9 →
      reg (stage r k) 3 = Roles.procAddr slot →
      reg (stage r k) 14 = num i →
      reg (stage r k) 4 = sp - 24 →
      Space (r.state k).cpu.external (sp - 24) (depth + 1) →
      Words (r.state k).cpu.external (sp - 24) [rbx0, r14_0, rbp0, ret] →
      LiveTables (r.state k).cpu.external →
      FdValidTable (r.state k).cpu.external slot →
      PipeIdxValid (r.state k).cpu.external →
      ∃ l,
        Reached r l root 0x202303 ∧
        reg (stage r l) 4 = sp - 24 ∧
        (∀ j, callee j → j ≠ 3 → j ≠ 4 → j ≠ 14 → reg (stage r l) j = reg (stage r k) j) ∧
        Words (r.state l).cpu.external (sp - 24) [rbx0, r14_0, rbp0, ret] ∧
        Flow r k l (FdLifecycleMask (sp - 24) slot) ∧
        (∀ j : Fin 32, i ≤ j.val →
          fdOfile (r.state l).cpu.external slot j = 0 ∧ fdFlags (r.state l).cpu.external slot j = 0#8) ∧
        (∀ j : Fin 32, j.val < i →
          fdOfile (r.state l).cpu.external slot j = fdOfile (r.state k).cpu.external slot j ∧
          fdFlags (r.state l).cpu.external slot j = fdFlags (r.state k).cpu.external slot j) ∧
        PipeIdxValid (r.state l).cpu.external := by
  intro n
  induction n with
  | zero =>
    intro i hi k h hrbx hr14 hrsp hspace hsaved live hvalid hpv
    have hilt : i < 32 := by omega
    obtain ⟨m, hm, hrbxM, hr14M, hrspM, hkeepM, _, hsavedM, flM, hzeroM1, hzeroM2, hotherM, hpvM⟩ :=
      fd_close_all_iter hdepth o h (fd := ⟨i, hilt⟩) hrbx hr14 hrsp hsp_lo hsp_hi hspace hsaved live hvalid hpv hnonPipe
    have s0 := inc64Step o hm 0x49 0xc6 (by decide) rfl rfl b2022d0
    have hr14' : reg (stage r (m + 1)) 14 = 32#64 := s0.val.trans (by
      change reg (stage r m) 14 + 1 = 32#64
      have hi31 : (⟨i, hilt⟩ : Fin 32).val = 31 := by dsimp; omega
      rw [hr14M, hi31]; decide)
    obtain ⟨s1, hf1⟩ := cmp64Imm8Step o s0.dest 0x49 0xfe 0x20 (by decide) rfl rfl b2022d3
    have hzf2 : cc (stage r (m + 2)) 4 = true := by
      rw [cc, hf1]; change (cmpSpec (reg (stage r (m + 1)) 14) 32#64).ZF = true
      rw [hr14', cmpSpec_ZF]; decide
    have s2 := cond8 o s1.dest 4 0x2a true hzf2 b2022d7 (by decide)
    have stL : Still r m (m + 3) := (s0.still.trans s1.still).trans s2.still
    refine ⟨m + 3, s2.dest,
      by rw [s2.regs, s1.regs, s0.other 4 (by decide), hrspM],
      fun j hc j3 j4 j14 => by rw [s2.regs, s1.regs, s0.other j j14, hkeepM j hc j3 j4 j14],
      keepSaved4 (Flow.plain (P := fun _ => False) stL) (fun _ _ _ h => h) hsavedM (by omega) hsp_hi,
      flM.trans (.plain stL),
      fun j hge => by
        have heq : j = ⟨i, hilt⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
        subst heq
        have hp := fdReadPreserved_still stL slot ⟨i, hilt⟩
        exact ⟨hp.1.trans hzeroM1, hp.2.trans hzeroM2⟩,
      fun j hlt => by
        have hne : j ≠ ⟨i, hilt⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
        have hp := fdReadPreserved_still stL slot j
        exact ⟨hp.1.trans (hotherM j hne).1, hp.2.trans (hotherM j hne).2⟩,
      pipeIdxValid_after_fdFlow (sp := sp - 24) (slot := slot) (Flow.plain stL) hpvM⟩
  | succ n ih =>
    intro i hi k h hrbx hr14 hrsp hspace hsaved live hvalid hpv
    have hilt : i < 32 := by omega
    obtain ⟨m, hm, hrbxM, hr14M, hrspM, hkeepM, hspaceM, hsavedM, flM, hzeroM1, hzeroM2, hotherM, hpvM⟩ :=
      fd_close_all_iter hdepth o h (fd := ⟨i, hilt⟩) hrbx hr14 hrsp hsp_lo hsp_hi hspace hsaved live hvalid hpv hnonPipe
    have s0 := inc64Step o hm 0x49 0xc6 (by decide) rfl rfl b2022d0
    have hr14' : reg (stage r (m + 1)) 14 = num (i + 1) := s0.val.trans (by
      change reg (stage r m) 14 + 1 = num (i + 1); rw [hr14M]
      apply BitVec.eq_of_toNat_eq; unfold num
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : Word).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
    obtain ⟨s1, hf1⟩ := cmp64Imm8Step o s0.dest 0x49 0xfe 0x20 (by decide) rfl rfl b2022d3
    have hzf2 : cc (stage r (m + 2)) 4 = false := by
      rw [cc, hf1]; change (cmpSpec (reg (stage r (m + 1)) 14) 32#64).ZF = false
      rw [hr14', cmpSpec_ZF]
      exact beq_eq_false_iff_ne.mpr (fun e => by
        have := congrArg BitVec.toNat e
        unfold num at this; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        change i + 1 = 32 at this; omega)
    have s2 := cond8 o s1.dest 4 0x2a false hzf2 b2022d7 (by decide)
    have stL : Still r m (m + 3) := (s0.still.trans s1.still).trans s2.still
    have hvalidNext : FdValidTable (r.state (m + 3)).cpu.external slot := by
      intro j
      have hp := fdReadPreserved_still stL slot j
      rw [hp.1]
      by_cases hj : j = ⟨i, hilt⟩
      · subst hj; omega
      · rw [(hotherM j hj).1]; exact hvalid j
    obtain ⟨l, hl, hrspL, hkeepL, hsavedL, flL, hzeroL, hkeepBelowL, hpvL⟩ := ih (i + 1) (by omega) (m + 3) s2.dest
      (by rw [s2.regs, s1.regs, s0.other 3 (by decide), hrbxM])
      (by rw [s2.regs, s1.regs, hr14'])
      (by rw [s2.regs, s1.regs, s0.other 4 (by decide), hrspM])
      (flowSpace (Flow.plain (P := fun _ => False) stL) hspaceM)
      (keepSaved4 (Flow.plain (P := fun _ => False) stL) (fun _ _ _ h => h) hsavedM (by omega) hsp_hi)
      ((live.flow flM).flow (P := fun _ => False) (.plain stL)) hvalidNext
      (pipeIdxValid_after_fdFlow (sp := sp - 24) (slot := slot) (Flow.plain stL) hpvM)
    refine ⟨l, hl, hrspL,
      fun j hc j3 j4 j14 => by rw [hkeepL j hc j3 j4 j14, s2.regs, s1.regs, s0.other j j14, hkeepM j hc j3 j4 j14],
      hsavedL, (flM.trans (.plain stL)).trans flL, ?_, ?_, hpvL⟩
    · intro j hge
      by_cases heq : j.val = i
      · have hj : j = ⟨i, hilt⟩ := Fin.ext heq; subst hj
        have h1 := hkeepBelowL ⟨i, hilt⟩ (by dsimp; omega)
        have h2 := fdReadPreserved_still stL slot ⟨i, hilt⟩
        exact ⟨h1.1.trans (h2.1.trans hzeroM1), h1.2.trans (h2.2.trans hzeroM2)⟩
      · exact hzeroL j (by omega)
    · intro j hlt
      have hne : j ≠ ⟨i, hilt⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
      have h1 := hkeepBelowL j (by omega)
      have h2 := fdReadPreserved_still stL slot j
      exact ⟨h1.1.trans (h2.1.trans (hotherM j hne).1), h1.2.trans (h2.2.trans (hotherM j hne).2)⟩

theorem fd_close_all {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x2022c0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 4)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (hnonPipe : OfilePutNonPipe r root depth) :
    ∃ l,
      OfilePutResult r k l root ret sp (FdLifecycleMask sp slot) ∧
      (∀ j : Fin 32,
        fdOfile (r.state l).cpu.external slot j = 0 ∧
        fdFlags (r.state l).cpu.external slot j = 0#8) ∧
      (∀ s' : Fin 16, s' ≠ slot → ∀ j : Fin 32,
        fdOfile (r.state l).cpu.external s' j = fdOfile (r.state k).cpu.external s' j ∧
        fdFlags (r.state l).cpu.external s' j = fdFlags (r.state k).cpu.external s' j) ∧
      PipeIdxValid (r.state l).cpu.external := by
  have c1 := sub8Bound hspace.fst; have c2 := sub8Bound hspace.rest.fst
  have c3 := sub8Bound hspace.rest.rest.fst; have c4 := sub8Bound hspace.rest.rest.rest.fst
  have hlo4 := hspace.rest.rest.rest.fst.lo; have hhi := hret.hi
  have hsp_lo : 0x1200000 + 32 ≤ sp.toNat := by omega
  have stk0 : Stack r k (depth + 4) [ret] := ⟨by rw [hsp]; exact hspace, by rw [hsp]; exact hret, True.intro⟩
  have p0 := push o h rfl stk0.free.fst 0x55 (by unfold PushOpcode; decide) b2022c0
  have stk1 := stk0.push p0
  have fl0 : Flow r k (k + 1) (StackPart sp) := pushFlow p0 (by rw [hsp]; exact Nat.le_refl _)
  have le1 : (reg (stage r (k + 1)) 4).toNat ≤ sp.toNat := by rw [p0.ptr, hsp]; exact sub8_le hspace.fst (Nat.le_refl _)
  have p1 := mov64RRStep o p0.dest 0x48 0xe5 (by decide) rfl b2022c1
  have stk2 := stk1.still p1.still (p1.other 4 (by decide))
  have le2 : (reg (stage r (k + 2)) 4).toNat ≤ sp.toNat := by rw [p1.other 4 (by decide)]; exact le1
  have p2 := pushHi o p1.dest rfl stk2.free.fst 0x56 (by unfold PushOpcode; decide) b2022c4
  have stk3 := stk2.push p2
  have fl2 : Flow r (k + 2) (k + 3) (StackPart sp) := pushFlow p2 le2
  have le3 : (reg (stage r (k + 3)) 4).toNat ≤ sp.toNat := by rw [p2.ptr]; exact sub8_le stk2.free.fst le2
  have p3 := push o p2.dest rfl stk3.free.fst 0x53 (by unfold PushOpcode; decide) b2022c6
  have stk4 := stk3.push p3
  have fl3 : Flow r (k + 3) (k + 4) (StackPart sp) := pushFlow p3 le3
  have p4 := mov64RRStep o p3.dest 0x48 0xfb (by decide) rfl b2022c7
  have stk5 := stk4.still p4.still (p4.other 4 (by decide))
  have p5 := xor32SelfRexStep o p4.dest 0x45 0xf6 (by decide) rfl rfl b2022ca
  have stk6 := stk5.still p5.still (p5.other 4 (by decide))
  have p6 := jump8 o p5.dest 0x0a b2022cd (by decide)
  have stk7 := stk6.still p6.still (p6.regs 4)
  have flPre : Flow r k (k + 7) (StackPart sp) :=
    (((fl0.trans (.plain p1.still)).trans fl2).trans fl3).trans (.plain ((p4.still.trans p5.still).trans p6.still))
  have hrsp7 : reg (stage r (k + 7)) 4 = sp - 24 := by
    rw [p6.regs, p5.other 4 (by decide), p4.other 4 (by decide), p3.ptr, p2.ptr, p1.other 4 (by decide), p0.ptr, hsp]
    apply BitVec.eq_of_toNat_eq
    rw [sub8_toNat (by omega), sub8_toNat (by omega), sub8_toNat (by omega),
      sub_word_toNat (by change 24 ≤ sp.toNat; omega)]
    change sp.toNat - 8 - 8 - 8 = sp.toNat - 24; omega
  have hrbx7 : reg (stage r (k + 7)) 3 = Roles.procAddr slot := by
    have hv : reg (stage r (k + 5)) 3 = reg (stage r (k + 4)) 7 := p4.val
    rw [p6.regs, p5.other 3 (by decide), hv, p3.regs 7 (by decide), p2.regs 7 (by decide),
      p1.other 7 (by decide), p0.regs 7 (by decide), hproc]
  have hr14_7 : reg (stage r (k + 7)) 14 = num 0 := by
    have hv : reg (stage r (k + 6)) 14 = 0 := p5.val
    rw [p6.regs, hv]; rfl
  have hsaved7 : Words (r.state (k + 7)).cpu.external (sp - 24)
      [reg (stage r k) 3, reg (stage r k) 14, reg (stage r k) 5, ret] := by
    have w7 := stk7.words
    rw [hrsp7] at w7
    change Words (r.state (k + 7)).cpu.external (sp - 24)
      [reg (stage r (k + 3)) 3, reg (stage r (k + 2)) 14, reg (stage r k) 5, ret] at w7
    have h3 : reg (stage r (k + 3)) 3 = reg (stage r k) 3 := by
      rw [p2.regs 3 (by decide), p1.other 3 (by decide), p0.regs 3 (by decide)]
    have h14 : reg (stage r (k + 2)) 14 = reg (stage r k) 14 := by
      rw [p1.other 14 (by decide), p0.regs 14 (by decide)]
    rw [h3, h14] at w7; exact w7
  have hspace7 : Space (r.state (k + 7)).cpu.external (sp - 24) (depth + 1) := by
    have fr := stk7.free; rwa [hrsp7] at fr
  have hvalid7 : FdValidTable (r.state (k + 7)).cpu.external slot := fun j => by
    rw [(fdReadPreserved_stack flPre slot j).1]; exact hvalid j
  have hpv7 : PipeIdxValid (r.state (k + 7)).cpu.external :=
    pipeIdxValid_after_fdFlow (sp := sp) (slot := slot) (flPre.allow fun _ => Or.inl) hpv
  obtain ⟨m, hm, hrspM, hkeepM, hsavedM, flLoop, hzeroM, _, hpvM⟩ :=
    fd_close_all_loop hdepth o hsp_lo hhi hnonPipe 31 0 (by omega) (k + 7)
      p6.dest hrbx7 hr14_7 hrsp7 hspace7 hsaved7 (live.flow flPre) hvalid7 hpv7
  obtain ⟨h24_16, h16_8, h8_0⟩ := sp_sub24_steps (by omega) hhi
  have e0 := pop o hm hrspM hsavedM.1 0x5b (by unfold PopOpcode; decide) (by decide) b202303
  have hrspE1 : reg (stage r (m + 1)) 4 = sp - 16 := e0.ptr.trans h24_16
  have hc1 : Contains (r.state (m + 1)).cpu.external (sp - 16) (reg (stage r k) 14) := by
    have := hsavedM.2.1.move e0.below; rwa [h24_16] at this
  have e1 := popHi o e0.dest hrspE1 hc1 0x5e (by unfold PopOpcode; decide) (by decide) b202304
  have hrspE2 : reg (stage r (m + 2)) 4 = sp - 8 := e1.ptr.trans h16_8
  have hc2 : Contains (r.state (m + 2)).cpu.external (sp - 8) (reg (stage r k) 5) := by
    have := (hsavedM.2.2.1.move e0.below).move e1.below; rw [h24_16, h16_8] at this; exact this
  have e2 := pop o e1.dest hrspE2 hc2 0x5d (by unfold PopOpcode; decide) (by decide) b202306
  have hrspE3 : reg (stage r (m + 3)) 4 = sp := e2.ptr.trans h8_0
  have hc3 : Contains (r.state (m + 3)).cpu.external sp ret := by
    have := ((hsavedM.2.2.2.1.move e0.below).move e1.below).move e2.below
    rw [h24_16, h16_8, h8_0] at this; exact this
  have e3 := leave o e2.dest hrspE3 hc3 hlow b202307
  have stE : Still r m (m + 4) := ((e0.still.trans e1.still).trans e2.still).trans e3.still
  have h24le : (sp - 24).toNat ≤ sp.toNat := by
    rw [sub_word_toNat (by change 24 ≤ sp.toNat; omega)]; omega
  have flLoop' : Flow r (k + 7) m (FdLifecycleMask sp slot) :=
    flLoop.allow fun _ hx => hx.elim (fun hs => .inl ⟨hs.1, Nat.lt_of_lt_of_le hs.2 h24le⟩) Or.inr
  have flAll : Flow r k (m + 4) (FdLifecycleMask sp slot) :=
    ((flPre.allow fun _ => Or.inl).trans flLoop').trans (.plain stE)
  refine ⟨m + 4, ⟨e3.dest, e3.val, ?_, flAll⟩, ?_, ?_,
    pipeIdxValid_after_fdFlow (sp := sp) (slot := slot) (Flow.plain stE) hpvM⟩
  · intro j hc j4
    by_cases j3 : j = 3
    · subst j; exact (e3.other 3 (by decide)).trans ((e2.regs 3 (by decide) (by decide)).trans ((e1.regs 3 (by decide) (by decide)).trans e0.val))
    by_cases j14 : j = 14
    · subst j; exact (e3.other 14 (by decide)).trans ((e2.regs 14 (by decide) (by decide)).trans e1.val)
    by_cases j5 : j = 5
    · subst j; exact (e3.other 5 (by decide)).trans e2.val
    rw [e3.other j j4, e2.regs j j5 j4, e1.regs j j14 j4, e0.regs j j3 j4,
      hkeepM j hc j3 j4 j14, p6.regs, p5.other j j14, p4.other j j3,
      p3.regs j j4, p2.regs j j4, p1.other j j5, p0.regs j j4]
  · intro j
    have hp := fdReadPreserved_still stE slot j
    exact ⟨hp.1.trans (hzeroM j (Nat.zero_le _)).1, hp.2.trans (hzeroM j (Nat.zero_le _)).2⟩
  · intro s' hne j
    exact fdReadPreserved_otherSlot flAll hne.symm j

private theorem b202310 : Slice 0x202310 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b202311 : Slice 0x202311 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b202314 : Slice 0x202314 [0x41, 0x56] := by constructor; decide; decide; kernel_rfl
private theorem b202316 : Slice 0x202316 [0x53] := by constructor; decide; decide; kernel_rfl
private theorem b202317 : Slice 0x202317 [0x48, 0x89, 0xfb] := by constructor; decide; decide; kernel_rfl
private theorem b20231a : Slice 0x20231a [0x45, 0x31, 0xf6] := by constructor; decide; decide; kernel_rfl
private theorem b20231d : Slice 0x20231d [0xeb, 0x0a] := by constructor; decide; decide; kernel_rfl
private theorem b202320 : Slice 0x202320 [0x49, 0xff, 0xc6] := by constructor; decide; decide; kernel_rfl
private theorem b202323 : Slice 0x202323 [0x49, 0x83, 0xfe, 0x20] := by constructor; decide; decide; kernel_rfl
private theorem b202327 : Slice 0x202327 [0x74, 0x35] := by constructor; decide; decide; kernel_rfl
private theorem b202329 : Slice 0x202329 [0x42, 0xf6, 0x84, 0xb3, 0x0a, 0x03, 0x00, 0x00, 0x03] := by constructor; decide; decide; kernel_rfl
private theorem b202332 : Slice 0x202332 [0x74, 0xec] := by constructor; decide; decide; kernel_rfl
private theorem b202334 : Slice 0x202334 [0x42, 0x0f, 0xb7, 0xbc, 0xb3, 0x08, 0x03, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20233d : Slice 0x20233d [0x66, 0x42, 0xc7, 0x84, 0xb3, 0x08, 0x03, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202348 : Slice 0x202348 [0x42, 0xc6, 0x84, 0xb3, 0x0a, 0x03, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202351 : Slice 0x202351 [0x85, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202353 : Slice 0x202353 [0x74, 0xcb] := by constructor; decide; decide; kernel_rfl
private theorem b202355 : Slice 0x202355 [0xff, 0xcf] := by constructor; decide; decide; kernel_rfl
private theorem b202357 : Slice 0x202357 [0xe8, 0x84, 0xfe, 0xff, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b20235c : Slice 0x20235c [0xeb, 0xc2] := by constructor; decide; decide; kernel_rfl
private theorem b20235e : Slice 0x20235e [0x5b] := by constructor; decide; decide; kernel_rfl
private theorem b20235f : Slice 0x20235f [0x41, 0x5e] := by constructor; decide; decide; kernel_rfl
private theorem b202361 : Slice 0x202361 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b202362 : Slice 0x202362 [0xc3] := by constructor; decide; decide; kernel_rfl

private theorem fd_close_on_exec_iter {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x202329)
    {slot : Fin 16} {fd : Fin 32} {rbx0 r14_0 rbp0 : Word}
    (hrbx : reg (stage r k) 3 = Roles.procAddr slot)
    (hr14 : reg (stage r k) 14 = num fd.val)
    (hrsp : reg (stage r k) 4 = sp - 24)
    (hsp_lo : 0x1200000 + 32 ≤ sp.toNat) (hsp_hi : sp.toNat + 8 ≤ 0x1600000)
    (hspace : Space (r.state k).cpu.external (sp - 24) (depth + 1))
    (hsaved : Words (r.state k).cpu.external (sp - 24) [rbx0, r14_0, rbp0, ret])
    (live : LiveTables (r.state k).cpu.external)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (hnonPipe : OfilePutNonPipe r root depth) :
    ∃ l,
      Reached r l root 0x202320 ∧
      reg (stage r l) 3 = Roles.procAddr slot ∧
      reg (stage r l) 14 = num fd.val ∧
      reg (stage r l) 4 = sp - 24 ∧
      (∀ j, callee j → j ≠ 3 → j ≠ 4 → j ≠ 14 → reg (stage r l) j = reg (stage r k) j) ∧
      Space (r.state l).cpu.external (sp - 24) (depth + 1) ∧
      Words (r.state l).cpu.external (sp - 24) [rbx0, r14_0, rbp0, ret] ∧
      Flow r k l (FdLifecycleMask (sp - 24) slot) ∧
      (if (fdFlags (r.state k).cpu.external slot fd &&& 3#8) ≠ 0#8 then
        fdOfile (r.state l).cpu.external slot fd = 0 ∧ fdFlags (r.state l).cpu.external slot fd = 0#8
       else
        fdOfile (r.state l).cpu.external slot fd = fdOfile (r.state k).cpu.external slot fd ∧
        fdFlags (r.state l).cpu.external slot fd = fdFlags (r.state k).cpu.external slot fd) ∧
      (∀ j' : Fin 32, j' ≠ fd →
        fdOfile (r.state l).cpu.external slot j' = fdOfile (r.state k).cpu.external slot j' ∧
        fdFlags (r.state l).cpu.external slot j' = fdFlags (r.state k).cpu.external slot j') ∧
      PipeIdxValid (r.state l).cpu.external := by
  have hfdB := fdAddr_bounds slot fd
  have hflB := fdFlagsAddr_val slot fd
  have hsp24 : (sp - 24).toNat = sp.toNat - 24 := sub_word_toNat (by change 24 ≤ sp.toNat; omega)
  have eqT : (AddrMode.sib 3 (some 14) 2 (.d32 0x30a)).addr (stage r k) (0x202329 + num (4 + 5)) =
      fdFlagsAddr slot fd := by
    change reg (stage r k) 3 + (reg (stage r k) 14 <<< 2) + (0x30a#32).signExtend 64 = fdFlagsAddr slot fd
    rw [hrbx, hr14]; exact fdFlags_sib_addr slot fd
  obtain ⟨st0, hzf1⟩ := testMem8Imm8RexStep o h 0x42 (by decide) (.sib 3 (some 14) 2 (.d32 0x30a))
    (by decide) rfl rfl 3 b202329 eqT (live.backed (by omega) (by omega))
  have st1 := cond8 o st0.dest 4 0xec
    (decide ((fdFlags (r.state k).cpu.external slot fd &&& 3#8) = 0#8)) hzf1 b202332 (by decide)
  have st02 : Still r k (k + 2) := st0.still.trans st1.still
  by_cases hmark : (fdFlags (r.state k).cpu.external slot fd &&& 3#8) ≠ 0#8
  ·
    have hd2 : Reached r (k + 2) root 0x202334 := by
      have := st1.dest
      rw [decide_eq_false hmark] at this; exact this
    have live2 : LiveTables (r.state (k + 2)).cpu.external := live.flow (P := fun _ => False) (.plain st02)
    have hfd2 : fdOfile (r.state (k + 2)).cpu.external slot fd = fdOfile (r.state k).cpu.external slot fd :=
      (fdReadPreserved_of_flow (P := fun _ => False) (Flow.plain st02) (fun _ _ h => h)).1
    have eq2 : (AddrMode.sib 3 (some 14) 2 (.d32 0x308)).addr (stage r (k + 2)) (0x202334 + num (4 + 5)) = fdAddr slot fd := by
      change reg (stage r (k + 2)) 3 + (reg (stage r (k + 2)) 14 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot fd
      rw [st1.regs, st0.regs, hrbx, st1.regs, st0.regs, hr14]; exact fd_sib_addr slot fd
    have s2 := movzwlRexStep o hd2 0x42 (by decide) 7 (.sib 3 (some 14) 2 (.d32 0x308)) (by decide) rfl rfl b202334 eq2
      (live2.backed (by omega) (by omega))
    have hrdi3 : lo (stage r (k + 3)) 7 = (memLoad (r.state k).cpu.external (fdAddr slot fd) 16).setWidth 32 := by
      have hv : reg (stage r (k + 3)) 7 = (memLoad (r.state (k + 2)).cpu.external (fdAddr slot fd) 16).setWidth 64 := s2.val
      unfold lo; rw [hv, BitVec.setWidth_setWidth (by decide), stillMemLoadEq st02 (fdAddr slot fd) 16 (by omega)]
    have live3 : LiveTables (r.state (k + 3)).cpu.external := live2.flow (P := fun _ => False) (.plain s2.still)
    have eq3 : (AddrMode.sib 3 (some 14) 2 (.d32 0x308)).addr (stage r (k + 3)) (0x20233d + num (6 + 5)) = fdAddr slot fd := by
      change reg (stage r (k + 3)) 3 + (reg (stage r (k + 3)) 14 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot fd
      rw [s2.other 3 (by decide), st1.regs, st0.regs, hrbx, s2.other 14 (by decide), st1.regs, st0.regs, hr14]
      exact fd_sib_addr slot fd
    obtain ⟨hr4, hregs4, hflow4, hafter4⟩ := store16ImmRexStep (P := FdSlotBytes slot fd) o s2.dest
      0x42 (by decide) (.sib 3 (some 14) 2 (.d32 0x308)) (by decide) rfl rfl 0#16 b20233d eq3
      (live3.writable (by omega) (by omega)) (by omega) (fun j hj => by
        simpa [BitVec.add_zero] using fdSlotStoreMask slot fd 0 2 (by decide) j hj)
    have live4 : LiveTables (r.state (k + 4)).cpu.external := live3.flow hflow4
    have eq4 : (AddrMode.sib 3 (some 14) 2 (.d32 0x30a)).addr (stage r (k + 4)) (0x202348 + num (4 + 5)) = fdFlagsAddr slot fd := by
      change reg (stage r (k + 4)) 3 + (reg (stage r (k + 4)) 14 <<< 2) + (0x30a#32).signExtend 64 = fdFlagsAddr slot fd
      rw [hregs4 3, s2.other 3 (by decide), st1.regs, st0.regs, hrbx,
        hregs4 14, s2.other 14 (by decide), st1.regs, st0.regs, hr14]
      exact fdFlags_sib_addr slot fd
    obtain ⟨hr5, hregs5, hflow5, hafter5⟩ := store8ImmRexStep (P := FdSlotBytes slot fd) o hr4
      0x42 (by decide) (.sib 3 (some 14) 2 (.d32 0x30a)) (by decide) rfl rfl 0#8 b202348 eq4
      (live4.writable (by omega) (by omega)) (by omega) (fun j hj => by
        rw [fdFlagsAddr_eq]; exact fdSlotStoreMask slot fd 2 1 (by decide) j hj)
    have hfdZero5 : fdOfile (r.state (k + 5)).cpu.external slot fd = 0 ∧
        fdFlags (r.state (k + 5)).cpu.external slot fd = 0#8 := by
      constructor
      · unfold fdOfile
        rw [memLoad_after_store_disjoint 16 hafter5 (by omega) (by omega) (.inl (by omega))]
        rw [memLoad_after_store_self hafter4 (by omega) (by decide) (by decide)]; rfl
      · unfold fdFlags; exact memLoad_after_store_self hafter5 (by omega) (by decide) (by decide)
    obtain ⟨s5, hzf6⟩ := test32SelfStep o hr5 0xff rfl rfl b202351
    have hrdi5 : lo (stage r (k + 5)) 7 = (memLoad (r.state k).cpu.external (fdAddr slot fd) 16).setWidth 32 := by
      unfold lo; rw [hregs5 7, hregs4 7]; exact hrdi3
    have hzf6' : cc (stage r (k + 6)) 4 = decide (fdOfile (r.state k).cpu.external slot fd = 0) := by
      rw [hzf6]; change decide (lo (stage r (k + 5)) 7 = 0#32) = _
      rw [hrdi5]; unfold fdOfile
      have hlt := (memLoad (r.state k).cpu.external (fdAddr slot fd) 16).isLt
      by_cases hz : (memLoad (r.state k).cpu.external (fdAddr slot fd) 16).toNat = 0
      · rw [decide_eq_true hz, decide_eq_true]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hz]; rfl
      · rw [decide_eq_false hz, decide_eq_false]
        intro e; apply hz
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at this; exact this
    have s6 := cond8 o s5.dest 4 0xcb (decide (fdOfile (r.state k).cpu.external slot fd = 0)) hzf6' b202353 (by decide)
    have fl07 : Flow r k (k + 7) (FdSlotBytes slot fd) :=
      (((Flow.plain (st02.trans s2.still)).trans hflow4).trans hflow5).trans (.plain (s5.still.trans s6.still))
    have fl07_gen : Flow r k (k + 7) (FdLifecycleMask (sp - 24) slot) :=
      fl07.allow fun _ h => .inr (.inl (fdSlotBytes_toProcFd slot fd h))
    have hfdZero7 : fdOfile (r.state (k + 7)).cpu.external slot fd = 0 ∧
        fdFlags (r.state (k + 7)).cpu.external slot fd = 0#8 := by
      have hs := fdReadPreserved_still (s5.still.trans s6.still) slot fd
      exact ⟨hs.1.trans hfdZero5.1, hs.2.trans hfdZero5.2⟩
    have hsaved7 : Words (r.state (k + 7)).cpu.external (sp - 24) [rbx0, r14_0, rbp0, ret] :=
      keepSaved4 fl07_gen (fun _ hge hlt => fdLifecycleMask_offStackAbove (sp - 24) slot hge hlt (by omega))
        hsaved (by omega) hsp_hi
    have hpv7 : PipeIdxValid (r.state (k + 7)).cpu.external :=
      pipeIdxValid_after_fdFlow (sp := sp - 24) (fl07.allow fun _ h => .inr (fdSlotBytes_toProcFd slot fd h)) hpv
    by_cases hz : fdOfile (r.state k).cpu.external slot fd = 0
    · have hd7 : Reached r (k + 7) root 0x202320 := by
        have := s6.dest; rw [decide_eq_true hz] at this; exact this
      refine ⟨k + 7, hd7,
        by rw [s6.regs, s5.regs, hregs5 3, hregs4 3, s2.other 3 (by decide), st1.regs, st0.regs, hrbx],
        by rw [s6.regs, s5.regs, hregs5 14, hregs4 14, s2.other 14 (by decide), st1.regs, st0.regs, hr14],
        by rw [s6.regs, s5.regs, hregs5 4, hregs4 4, s2.other 4 (by decide), st1.regs, st0.regs, hrsp],
        fun j hc _ _ _ => by
          have j7 : j ≠ 7 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          rw [s6.regs, s5.regs, hregs5 j, hregs4 j, s2.other j j7, st1.regs, st0.regs],
        flowSpace fl07 hspace, hsaved7, fl07_gen, by rw [ite_eq_left hmark]; exact hfdZero7,
        fun j' hne => fdReadPreserved_otherFd (.inr hne.symm) fl07, hpv7⟩
    · have hd7 : Reached r (k + 7) root 0x202355 := by
        have := s6.dest; rw [decide_eq_false hz] at this; exact this
      have hle128 : fdOfile (r.state k).cpu.external slot fd ≤ 128 := hvalid fd
      let idx : Fin 128 := ⟨fdOfile (r.state k).cpu.external slot fd - 1, by omega⟩
      obtain ⟨s7, _⟩ := dec32Step o hd7 0xcf rfl rfl b202355
      have hrdi8 : lo (stage r (k + 8)) 7 = BitVec.ofNat 32 idx.val := by
        have hv : reg (stage r (k + 8)) 7 = (lo (stage r (k + 7)) 7 - 1).setWidth 64 := s7.val
        unfold lo; rw [hv, lo_of_setWidth64]
        have hlo7 : lo (stage r (k + 7)) 7 = (memLoad (r.state k).cpu.external (fdAddr slot fd) 16).setWidth 32 := by
          unfold lo; rw [s6.regs, s5.regs]; exact hrdi5
        rw [hlo7]; apply BitVec.eq_of_toNat_eq
        have hlt := (memLoad (r.state k).cpu.external (fdAddr slot fd) 16).isLt
        rw [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega : (memLoad (r.state k).cpu.external (fdAddr slot fd) 16).toNat < 2^32),
          Nat.mod_eq_of_lt (by omega : idx.val < 2^32)]
        change (2^32 - 1 + fdOfile (r.state k).cpu.external slot fd) % 2^32 =
          fdOfile (r.state k).cpu.external slot fd - 1
        omega
      have hsp8 : reg (stage r (k + 8)) 4 = sp - 24 := by
        rw [s7.other 4 (by decide), s6.regs, s5.regs, hregs5 4, hregs4 4, s2.other 4 (by decide), st1.regs, st0.regs, hrsp]
      have hsp8Space : Space (r.state (k + 8)).cpu.external (sp - 24) (depth + 1) :=
        flowSpace (fl07.trans (.plain s7.still)) hspace
      have p8 := call o s7.dest (by rw [hsp8]) hsp8Space.fst 0xfffffe84#32 b202357 (by decide)
      have hsp9 : reg (stage r (k + 9)) 4 = sp - 24 - 8 := p8.ptr
      have hret9 : Contains (r.state (k + 9)).cpu.external (sp - 24 - 8) 0x20235c :=
        ⟨p8.keep hsp8Space.fst, p8.top⟩
      have hsp9Space : Space (r.state (k + 9)).cpu.external (sp - 24 - 8) depth :=
        hsp8Space.rest.move fun _ c => p8.keep c
      have flP8 : Flow r (k + 8) (k + 9) (StackPart (sp - 24)) := Flow.push p8 (by rw [sub8_toNat (by omega)]; omega)
      have fl09 : Flow r k (k + 9) (FdLifecycleMask (sp - 24) slot) :=
        (fl07_gen.trans (.plain s7.still)).trans (flP8.allow fun _ => Or.inl)
      have hsp32_le : (sp - 24 - 8).toNat ≤ (sp - 24).toNat := by
        rw [sub8_toNat (by omega)]; omega
      have harg9 : lo (stage r (k + 9)) 7 = BitVec.ofNat 32 idx.val := by
        unfold lo; rw [p8.regs 7 (by decide)]; exact hrdi8
      have hpv9 : PipeIdxValid (r.state (k + 9)).cpu.external :=
        pipeIdxValid_after_fdFlow (sp := sp - 24) (slot := slot)
          (((Flow.plain (P := StackPart (sp - 24)) s7.still).trans flP8).allow fun _ => Or.inl) hpv7
      obtain ⟨m, resPut, hpvM⟩ := ofile_put_any hdepth o p8.dest hsp9 hret9 hsp9Space (by decide)
        (live.flow fl09) harg9 hpv9 hnonPipe
      have sM := jump8 o resPut.dest 0xc2 b20235c (by decide)
      have flPut : Flow r (k + 9) m (FdLifecycleMask (sp - 24) slot) :=
        resPut.flow.allow fun _ => fdLifecycleMask_of_ofilePut hsp32_le slot idx
      have flAll : Flow r k (m + 1) (FdLifecycleMask (sp - 24) slot) :=
        (fl09.trans flPut).trans (.plain sM.still)
      have hfdPost : ∀ s' j',
          fdOfile (r.state (m + 1)).cpu.external s' j' = fdOfile (r.state (k + 7)).cpu.external s' j' ∧
          fdFlags (r.state (m + 1)).cpu.external s' j' = fdFlags (r.state (k + 7)).cpu.external s' j' := by
        intro s' j'
        have h1 := fdReadPreserved_stack ((Flow.plain s7.still).trans flP8) s' j'
        have h2 := fdReadPreserved_ofilePut resPut.flow s' j'
        have h3 := fdReadPreserved_still sM.still s' j'
        exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩
      refine ⟨m + 1, sM.dest,
        by rw [sM.regs, resPut.callee 3 (by unfold callee; decide) (by decide), p8.regs 3 (by decide),
              s7.other 3 (by decide), s6.regs, s5.regs, hregs5 3, hregs4 3, s2.other 3 (by decide), st1.regs, st0.regs, hrbx],
        by rw [sM.regs, resPut.callee 14 (by unfold callee; decide) (by decide), p8.regs 14 (by decide),
              s7.other 14 (by decide), s6.regs, s5.regs, hregs5 14, hregs4 14, s2.other 14 (by decide), st1.regs, st0.regs, hr14],
        by rw [sM.regs, resPut.rsp, BitVec.sub_add_cancel],
        fun j hc _ j4 _ => by
          have j7 : j ≠ 7 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          rw [sM.regs, resPut.callee j hc j4, p8.regs j j4, s7.other j j7, s6.regs, s5.regs,
            hregs5 j, hregs4 j, s2.other j j7, st1.regs, st0.regs],
        flowSpace flAll hspace,
        keepSaved4 flAll (fun _ hge hlt => fdLifecycleMask_offStackAbove (sp - 24) slot hge hlt (by omega))
          hsaved (by omega) hsp_hi,
        flAll,
        by rw [ite_eq_left hmark]; exact ⟨(hfdPost slot fd).1.trans hfdZero7.1, (hfdPost slot fd).2.trans hfdZero7.2⟩,
        fun j' hne => by
          have h1 := fdReadPreserved_otherFd (s2 := slot) (f2 := j') (.inr hne.symm) fl07
          exact ⟨(hfdPost slot j').1.trans h1.1, (hfdPost slot j').2.trans h1.2⟩,
        pipeIdxValid_after_fdFlow (sp := sp - 24) (slot := slot) (Flow.plain sM.still) hpvM⟩
  ·
    have h0 : (fdFlags (r.state k).cpu.external slot fd &&& 3#8) = 0#8 := Classical.byContradiction hmark
    have hd2 : Reached r (k + 2) root 0x202320 := by
      have := st1.dest; rw [decide_eq_true h0] at this; exact this
    refine ⟨k + 2, hd2,
      by rw [st1.regs, st0.regs, hrbx], by rw [st1.regs, st0.regs, hr14], by rw [st1.regs, st0.regs, hrsp],
      fun j _ _ _ _ => by rw [st1.regs, st0.regs],
      flowSpace (Flow.plain (P := fun _ => False) st02) hspace,
      keepSaved4 (Flow.plain (P := fun _ => False) st02) (fun _ _ _ h => h) hsaved (by omega) hsp_hi,
      Flow.plain st02,
      by rw [ite_eq_right hmark]; exact fdReadPreserved_of_flow (P := fun _ => False) (Flow.plain st02) (fun _ _ h => h),
      fun j' _ => fdReadPreserved_of_flow (P := fun _ => False) (Flow.plain st02) (fun _ _ h => h),
      pipeIdxValid_after_fdFlow (sp := sp - 24) (slot := slot) (Flow.plain st02) hpv⟩

private theorem fd_close_on_exec_loop {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) {slot : Fin 16} {rbx0 r14_0 rbp0 : Word}
    (hsp_lo : 0x1200000 + 32 ≤ sp.toNat) (hsp_hi : sp.toNat + 8 ≤ 0x1600000)
    (hnonPipe : OfilePutNonPipe r root depth) :
    ∀ (n i : Nat) (_hi : i + (n + 1) = 32) (k : Nat),
      Reached r k root 0x202329 →
      reg (stage r k) 3 = Roles.procAddr slot →
      reg (stage r k) 14 = num i →
      reg (stage r k) 4 = sp - 24 →
      Space (r.state k).cpu.external (sp - 24) (depth + 1) →
      Words (r.state k).cpu.external (sp - 24) [rbx0, r14_0, rbp0, ret] →
      LiveTables (r.state k).cpu.external →
      FdValidTable (r.state k).cpu.external slot →
      PipeIdxValid (r.state k).cpu.external →
      ∃ l,
        Reached r l root 0x20235e ∧
        reg (stage r l) 4 = sp - 24 ∧
        (∀ j, callee j → j ≠ 3 → j ≠ 4 → j ≠ 14 → reg (stage r l) j = reg (stage r k) j) ∧
        Words (r.state l).cpu.external (sp - 24) [rbx0, r14_0, rbp0, ret] ∧
        Flow r k l (FdLifecycleMask (sp - 24) slot) ∧
        (∀ j : Fin 32, i ≤ j.val →
          if (fdFlags (r.state k).cpu.external slot j &&& 3#8) ≠ 0#8 then
            fdOfile (r.state l).cpu.external slot j = 0 ∧ fdFlags (r.state l).cpu.external slot j = 0#8
          else
            fdOfile (r.state l).cpu.external slot j = fdOfile (r.state k).cpu.external slot j ∧
            fdFlags (r.state l).cpu.external slot j = fdFlags (r.state k).cpu.external slot j) ∧
        (∀ j : Fin 32, j.val < i →
          fdOfile (r.state l).cpu.external slot j = fdOfile (r.state k).cpu.external slot j ∧
          fdFlags (r.state l).cpu.external slot j = fdFlags (r.state k).cpu.external slot j) ∧
        PipeIdxValid (r.state l).cpu.external := by
  intro n
  induction n with
  | zero =>
    intro i hi k h hrbx hr14 hrsp hspace hsaved live hvalid hpv
    have hilt : i < 32 := by omega
    obtain ⟨m, hm, hrbxM, hr14M, hrspM, hkeepM, _, hsavedM, flM, hselfM, hotherM, hpvM⟩ :=
      fd_close_on_exec_iter hdepth o h (fd := ⟨i, hilt⟩) hrbx hr14 hrsp hsp_lo hsp_hi hspace hsaved live hvalid hpv hnonPipe
    have s0 := inc64Step o hm 0x49 0xc6 (by decide) rfl rfl b202320
    have hr14' : reg (stage r (m + 1)) 14 = 32#64 := s0.val.trans (by
      change reg (stage r m) 14 + 1 = 32#64
      have hi31 : (⟨i, hilt⟩ : Fin 32).val = 31 := by dsimp; omega
      rw [hr14M, hi31]; decide)
    obtain ⟨s1, hf1⟩ := cmp64Imm8Step o s0.dest 0x49 0xfe 0x20 (by decide) rfl rfl b202323
    have hzf2 : cc (stage r (m + 2)) 4 = true := by
      rw [cc, hf1]; change (cmpSpec (reg (stage r (m + 1)) 14) 32#64).ZF = true
      rw [hr14', cmpSpec_ZF]; decide
    have s2 := cond8 o s1.dest 4 0x35 true hzf2 b202327 (by decide)
    have stL : Still r m (m + 3) := (s0.still.trans s1.still).trans s2.still
    refine ⟨m + 3, s2.dest,
      by rw [s2.regs, s1.regs, s0.other 4 (by decide), hrspM],
      fun j hc j3 j4 j14 => by rw [s2.regs, s1.regs, s0.other j j14, hkeepM j hc j3 j4 j14],
      keepSaved4 (Flow.plain (P := fun _ => False) stL) (fun _ _ _ h => h) hsavedM (by omega) hsp_hi,
      flM.trans (.plain stL),
      fun j hge => by
        have heq : j = ⟨i, hilt⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
        subst heq
        have hp := fdReadPreserved_still stL slot ⟨i, hilt⟩
        by_cases hm' : (fdFlags (r.state k).cpu.external slot ⟨i, hilt⟩ &&& 3#8) ≠ 0#8
        · rw [ite_eq_left hm'] at hselfM ⊢; exact ⟨hp.1.trans hselfM.1, hp.2.trans hselfM.2⟩
        · rw [ite_eq_right hm'] at hselfM ⊢; exact ⟨hp.1.trans hselfM.1, hp.2.trans hselfM.2⟩,
      fun j hlt => by
        have hne : j ≠ ⟨i, hilt⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
        have hp := fdReadPreserved_still stL slot j
        exact ⟨hp.1.trans (hotherM j hne).1, hp.2.trans (hotherM j hne).2⟩,
      pipeIdxValid_after_fdFlow (sp := sp - 24) (slot := slot) (Flow.plain stL) hpvM⟩
  | succ n ih =>
    intro i hi k h hrbx hr14 hrsp hspace hsaved live hvalid hpv
    have hilt : i < 32 := by omega
    obtain ⟨m, hm, hrbxM, hr14M, hrspM, hkeepM, hspaceM, hsavedM, flM, hselfM, hotherM, hpvM⟩ :=
      fd_close_on_exec_iter hdepth o h (fd := ⟨i, hilt⟩) hrbx hr14 hrsp hsp_lo hsp_hi hspace hsaved live hvalid hpv hnonPipe
    have s0 := inc64Step o hm 0x49 0xc6 (by decide) rfl rfl b202320
    have hr14' : reg (stage r (m + 1)) 14 = num (i + 1) := s0.val.trans (by
      change reg (stage r m) 14 + 1 = num (i + 1); rw [hr14M]
      apply BitVec.eq_of_toNat_eq; unfold num
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : Word).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
    obtain ⟨s1, hf1⟩ := cmp64Imm8Step o s0.dest 0x49 0xfe 0x20 (by decide) rfl rfl b202323
    have hzf2 : cc (stage r (m + 2)) 4 = false := by
      rw [cc, hf1]; change (cmpSpec (reg (stage r (m + 1)) 14) 32#64).ZF = false
      rw [hr14', cmpSpec_ZF]
      exact beq_eq_false_iff_ne.mpr (fun e => by
        have := congrArg BitVec.toNat e
        unfold num at this; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        change i + 1 = 32 at this; omega)
    have s2 := cond8 o s1.dest 4 0x35 false hzf2 b202327 (by decide)
    have stL : Still r m (m + 3) := (s0.still.trans s1.still).trans s2.still
    have hvalidNext : FdValidTable (r.state (m + 3)).cpu.external slot := by
      intro j
      have hp := fdReadPreserved_still stL slot j
      rw [hp.1]
      by_cases hj : j = ⟨i, hilt⟩
      · subst hj
        by_cases hm' : (fdFlags (r.state k).cpu.external slot ⟨i, hilt⟩ &&& 3#8) ≠ 0#8
        · rw [ite_eq_left hm'] at hselfM; omega
        · rw [ite_eq_right hm'] at hselfM; rw [hselfM.1]; exact hvalid _
      · rw [(hotherM j hj).1]; exact hvalid j
    obtain ⟨l, hl, hrspL, hkeepL, hsavedL, flL, htailL, hkeepBelowL, hpvL⟩ := ih (i + 1) (by omega) (m + 3) s2.dest
      (by rw [s2.regs, s1.regs, s0.other 3 (by decide), hrbxM])
      (by rw [s2.regs, s1.regs, hr14'])
      (by rw [s2.regs, s1.regs, s0.other 4 (by decide), hrspM])
      (flowSpace (Flow.plain (P := fun _ => False) stL) hspaceM)
      (keepSaved4 (Flow.plain (P := fun _ => False) stL) (fun _ _ _ h => h) hsavedM (by omega) hsp_hi)
      ((live.flow flM).flow (P := fun _ => False) (.plain stL)) hvalidNext
      (pipeIdxValid_after_fdFlow (sp := sp - 24) (slot := slot) (Flow.plain stL) hpvM)
    refine ⟨l, hl, hrspL,
      fun j hc j3 j4 j14 => by rw [hkeepL j hc j3 j4 j14, s2.regs, s1.regs, s0.other j j14, hkeepM j hc j3 j4 j14],
      hsavedL, (flM.trans (.plain stL)).trans flL, ?_, ?_, hpvL⟩
    · intro j hge
      by_cases heq : j.val = i
      · have hj : j = ⟨i, hilt⟩ := Fin.ext heq; subst hj
        have h1 := hkeepBelowL ⟨i, hilt⟩ (by dsimp; omega)
        have h2 := fdReadPreserved_still stL slot ⟨i, hilt⟩
        by_cases hm' : (fdFlags (r.state k).cpu.external slot ⟨i, hilt⟩ &&& 3#8) ≠ 0#8
        · rw [ite_eq_left hm'] at hselfM ⊢; exact ⟨h1.1.trans (h2.1.trans hselfM.1), h1.2.trans (h2.2.trans hselfM.2)⟩
        · rw [ite_eq_right hm'] at hselfM ⊢; exact ⟨h1.1.trans (h2.1.trans hselfM.1), h1.2.trans (h2.2.trans hselfM.2)⟩
      · have hne : j ≠ ⟨i, hilt⟩ := fun e => heq (congrArg Fin.val e)
        have h2 := fdReadPreserved_still stL slot j
        have ho := hotherM j hne
        have htl := htailL j (by omega)
        rw [h2.1, h2.2, ho.1, ho.2] at htl
        exact htl
    · intro j hlt
      have hne : j ≠ ⟨i, hilt⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
      have h1 := hkeepBelowL j (by omega)
      have h2 := fdReadPreserved_still stL slot j
      exact ⟨h1.1.trans (h2.1.trans (hotherM j hne).1), h1.2.trans (h2.2.trans (hotherM j hne).2)⟩

theorem fd_close_on_exec {depth : Nat} (hdepth : 3 ≤ depth)
    (o : Ordinary r) (h : Reached r k root 0x202310)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp (depth + 4)) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hvalid : FdValidTable (r.state k).cpu.external slot)
    (hpv : PipeIdxValid (r.state k).cpu.external)
    (hnonPipe : OfilePutNonPipe r root depth) :
    ∃ l,
      OfilePutResult r k l root ret sp (FdLifecycleMask sp slot) ∧
      (∀ j : Fin 32,
        if (fdFlags (r.state k).cpu.external slot j &&& 3#8) ≠ 0#8 then
          fdOfile (r.state l).cpu.external slot j = 0 ∧ fdFlags (r.state l).cpu.external slot j = 0#8
        else
          fdOfile (r.state l).cpu.external slot j = fdOfile (r.state k).cpu.external slot j ∧
          fdFlags (r.state l).cpu.external slot j = fdFlags (r.state k).cpu.external slot j) ∧
      (∀ s' : Fin 16, s' ≠ slot → ∀ j : Fin 32,
        fdOfile (r.state l).cpu.external s' j = fdOfile (r.state k).cpu.external s' j ∧
        fdFlags (r.state l).cpu.external s' j = fdFlags (r.state k).cpu.external s' j) ∧
      PipeIdxValid (r.state l).cpu.external := by
  have c1 := sub8Bound hspace.fst; have c2 := sub8Bound hspace.rest.fst
  have c3 := sub8Bound hspace.rest.rest.fst; have c4 := sub8Bound hspace.rest.rest.rest.fst
  have hlo4 := hspace.rest.rest.rest.fst.lo; have hhi := hret.hi
  have hsp_lo : 0x1200000 + 32 ≤ sp.toNat := by omega
  have stk0 : Stack r k (depth + 4) [ret] := ⟨by rw [hsp]; exact hspace, by rw [hsp]; exact hret, True.intro⟩
  have p0 := push o h rfl stk0.free.fst 0x55 (by unfold PushOpcode; decide) b202310
  have stk1 := stk0.push p0
  have fl0 : Flow r k (k + 1) (StackPart sp) := pushFlow p0 (by rw [hsp]; exact Nat.le_refl _)
  have le1 : (reg (stage r (k + 1)) 4).toNat ≤ sp.toNat := by rw [p0.ptr, hsp]; exact sub8_le hspace.fst (Nat.le_refl _)
  have p1 := mov64RRStep o p0.dest 0x48 0xe5 (by decide) rfl b202311
  have stk2 := stk1.still p1.still (p1.other 4 (by decide))
  have le2 : (reg (stage r (k + 2)) 4).toNat ≤ sp.toNat := by rw [p1.other 4 (by decide)]; exact le1
  have p2 := pushHi o p1.dest rfl stk2.free.fst 0x56 (by unfold PushOpcode; decide) b202314
  have stk3 := stk2.push p2
  have fl2 : Flow r (k + 2) (k + 3) (StackPart sp) := pushFlow p2 le2
  have le3 : (reg (stage r (k + 3)) 4).toNat ≤ sp.toNat := by rw [p2.ptr]; exact sub8_le stk2.free.fst le2
  have p3 := push o p2.dest rfl stk3.free.fst 0x53 (by unfold PushOpcode; decide) b202316
  have stk4 := stk3.push p3
  have fl3 : Flow r (k + 3) (k + 4) (StackPart sp) := pushFlow p3 le3
  have p4 := mov64RRStep o p3.dest 0x48 0xfb (by decide) rfl b202317
  have stk5 := stk4.still p4.still (p4.other 4 (by decide))
  have p5 := xor32SelfRexStep o p4.dest 0x45 0xf6 (by decide) rfl rfl b20231a
  have stk6 := stk5.still p5.still (p5.other 4 (by decide))
  have p6 := jump8 o p5.dest 0x0a b20231d (by decide)
  have stk7 := stk6.still p6.still (p6.regs 4)
  have flPre : Flow r k (k + 7) (StackPart sp) :=
    (((fl0.trans (.plain p1.still)).trans fl2).trans fl3).trans (.plain ((p4.still.trans p5.still).trans p6.still))
  have hrsp7 : reg (stage r (k + 7)) 4 = sp - 24 := by
    rw [p6.regs, p5.other 4 (by decide), p4.other 4 (by decide), p3.ptr, p2.ptr, p1.other 4 (by decide), p0.ptr, hsp]
    apply BitVec.eq_of_toNat_eq
    rw [sub8_toNat (by omega), sub8_toNat (by omega), sub8_toNat (by omega),
      sub_word_toNat (by change 24 ≤ sp.toNat; omega)]
    change sp.toNat - 8 - 8 - 8 = sp.toNat - 24; omega
  have hrbx7 : reg (stage r (k + 7)) 3 = Roles.procAddr slot := by
    have hv : reg (stage r (k + 5)) 3 = reg (stage r (k + 4)) 7 := p4.val
    rw [p6.regs, p5.other 3 (by decide), hv, p3.regs 7 (by decide), p2.regs 7 (by decide),
      p1.other 7 (by decide), p0.regs 7 (by decide), hproc]
  have hr14_7 : reg (stage r (k + 7)) 14 = num 0 := by
    have hv : reg (stage r (k + 6)) 14 = 0 := p5.val
    rw [p6.regs, hv]; rfl
  have hsaved7 : Words (r.state (k + 7)).cpu.external (sp - 24)
      [reg (stage r k) 3, reg (stage r k) 14, reg (stage r k) 5, ret] := by
    have w7 := stk7.words
    rw [hrsp7] at w7
    change Words (r.state (k + 7)).cpu.external (sp - 24)
      [reg (stage r (k + 3)) 3, reg (stage r (k + 2)) 14, reg (stage r k) 5, ret] at w7
    have h3 : reg (stage r (k + 3)) 3 = reg (stage r k) 3 := by
      rw [p2.regs 3 (by decide), p1.other 3 (by decide), p0.regs 3 (by decide)]
    have h14 : reg (stage r (k + 2)) 14 = reg (stage r k) 14 := by
      rw [p1.other 14 (by decide), p0.regs 14 (by decide)]
    rw [h3, h14] at w7; exact w7
  have hspace7 : Space (r.state (k + 7)).cpu.external (sp - 24) (depth + 1) := by
    have fr := stk7.free; rwa [hrsp7] at fr
  have hvalid7 : FdValidTable (r.state (k + 7)).cpu.external slot := fun j => by
    rw [(fdReadPreserved_stack flPre slot j).1]; exact hvalid j
  have hpv7 : PipeIdxValid (r.state (k + 7)).cpu.external :=
    pipeIdxValid_after_fdFlow (sp := sp) (slot := slot) (flPre.allow fun _ => Or.inl) hpv
  obtain ⟨m, hm, hrspM, hkeepM, hsavedM, flLoop, hspecM, _, hpvM⟩ :=
    fd_close_on_exec_loop hdepth o hsp_lo hhi hnonPipe 31 0 (by omega) (k + 7)
      p6.dest hrbx7 hr14_7 hrsp7 hspace7 hsaved7 (live.flow flPre) hvalid7 hpv7
  obtain ⟨h24_16, h16_8, h8_0⟩ := sp_sub24_steps (by omega) hhi
  have e0 := pop o hm hrspM hsavedM.1 0x5b (by unfold PopOpcode; decide) (by decide) b20235e
  have hrspE1 : reg (stage r (m + 1)) 4 = sp - 16 := e0.ptr.trans h24_16
  have hc1 : Contains (r.state (m + 1)).cpu.external (sp - 16) (reg (stage r k) 14) := by
    have := hsavedM.2.1.move e0.below; rwa [h24_16] at this
  have e1 := popHi o e0.dest hrspE1 hc1 0x5e (by unfold PopOpcode; decide) (by decide) b20235f
  have hrspE2 : reg (stage r (m + 2)) 4 = sp - 8 := e1.ptr.trans h16_8
  have hc2 : Contains (r.state (m + 2)).cpu.external (sp - 8) (reg (stage r k) 5) := by
    have := (hsavedM.2.2.1.move e0.below).move e1.below; rw [h24_16, h16_8] at this; exact this
  have e2 := pop o e1.dest hrspE2 hc2 0x5d (by unfold PopOpcode; decide) (by decide) b202361
  have hrspE3 : reg (stage r (m + 3)) 4 = sp := e2.ptr.trans h8_0
  have hc3 : Contains (r.state (m + 3)).cpu.external sp ret := by
    have := ((hsavedM.2.2.2.1.move e0.below).move e1.below).move e2.below
    rw [h24_16, h16_8, h8_0] at this; exact this
  have e3 := leave o e2.dest hrspE3 hc3 hlow b202362
  have stE : Still r m (m + 4) := ((e0.still.trans e1.still).trans e2.still).trans e3.still
  have h24le : (sp - 24).toNat ≤ sp.toNat := by
    rw [sub_word_toNat (by change 24 ≤ sp.toNat; omega)]; omega
  have flLoop' : Flow r (k + 7) m (FdLifecycleMask sp slot) :=
    flLoop.allow fun _ hx => hx.elim (fun hs => .inl ⟨hs.1, Nat.lt_of_lt_of_le hs.2 h24le⟩) Or.inr
  have flAll : Flow r k (m + 4) (FdLifecycleMask sp slot) :=
    ((flPre.allow fun _ => Or.inl).trans flLoop').trans (.plain stE)
  refine ⟨m + 4, ⟨e3.dest, e3.val, ?_, flAll⟩, ?_, ?_,
    pipeIdxValid_after_fdFlow (sp := sp) (slot := slot) (Flow.plain stE) hpvM⟩
  · intro j hc j4
    by_cases j3 : j = 3
    · subst j; exact (e3.other 3 (by decide)).trans ((e2.regs 3 (by decide) (by decide)).trans ((e1.regs 3 (by decide) (by decide)).trans e0.val))
    by_cases j14 : j = 14
    · subst j; exact (e3.other 14 (by decide)).trans ((e2.regs 14 (by decide) (by decide)).trans e1.val)
    by_cases j5 : j = 5
    · subst j; exact (e3.other 5 (by decide)).trans e2.val
    rw [e3.other j j4, e2.regs j j5 j4, e1.regs j j14 j4, e0.regs j j3 j4,
      hkeepM j hc j3 j4 j14, p6.regs, p5.other j j14, p4.other j j3,
      p3.regs j j4, p2.regs j j4, p1.other j j5, p0.regs j j4]
  · intro j
    have hpre := fdReadPreserved_stack flPre slot j
    have hpost := fdReadPreserved_still stE slot j
    have hspj := hspecM j (Nat.zero_le _)
    rw [hpre.1, hpre.2] at hspj
    by_cases hm' : (fdFlags (r.state k).cpu.external slot j &&& 3#8) ≠ 0#8
    · rw [ite_eq_left hm'] at hspj ⊢; exact ⟨hpost.1.trans hspj.1, hpost.2.trans hspj.2⟩
    · rw [ite_eq_right hm'] at hspj ⊢; exact ⟨hpost.1.trans hspj.1, hpost.2.trans hspj.2⟩
  · intro s' hne j
    exact fdReadPreserved_otherSlot flAll hne.symm j

end Channel
end JobChannel.HTTPS.Agent.Low
