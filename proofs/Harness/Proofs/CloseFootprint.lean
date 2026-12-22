import Harness.Proofs.FdLifecycle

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
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (load32LowStep store32ImmStep)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)

variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}

open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (cmp64Imm8Step)
open _root_.JobChannel.HTTPS.Agent.Low.Trap (mov64Imm32Step)

private theorem b2021e0 : Slice 0x2021e0 [0x89, 0xf8] := by constructor; decide; decide; kernel_rfl
private theorem b2021e2 : Slice 0x2021e2 [0x48, 0x8d, 0x04, 0x40] := by constructor; decide; decide; kernel_rfl
private theorem b2021e6 : Slice 0x2021e6 [0x8b, 0x0c, 0xc5, 0x60, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2021ed : Slice 0x2021ed [0x85, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b2021ef : Slice 0x2021ef [0x74, 0x0e] := by constructor; decide; decide; kernel_rfl
private theorem b2021f1 : Slice 0x2021f1 [0x48, 0x8d, 0x14, 0xc5, 0x60, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2021f9 : Slice 0x2021f9 [0xff, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b2021fb : Slice 0x2021fb [0x89, 0x0a] := by constructor; decide; decide; kernel_rfl
private theorem b2021fd : Slice 0x2021fd [0x74, 0x01] := by constructor; decide; decide; kernel_rfl
private theorem b202200 : Slice 0x202200 [0x55] := by constructor; decide; decide; kernel_rfl
private theorem b202201 : Slice 0x202201 [0x48, 0x89, 0xe5] := by constructor; decide; decide; kernel_rfl
private theorem b202204 : Slice 0x202204 [0x53] := by constructor; decide; decide; kernel_rfl
private theorem b202205 : Slice 0x202205 [0x50] := by constructor; decide; decide; kernel_rfl
private theorem b202206 : Slice 0x202206 [0x48, 0x8d, 0x1c, 0xc5, 0x64, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20220e : Slice 0x20220e [0x8b, 0x0c, 0xc5, 0x64, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202215 : Slice 0x202215 [0x8d, 0x51, 0xff] := by constructor; decide; decide; kernel_rfl
private theorem b202218 : Slice 0x202218 [0x83, 0xfa, 0x02] := by constructor; decide; decide; kernel_rfl
private theorem b20221b : Slice 0x20221b [0x72, 0x3e] := by constructor; decide; decide; kernel_rfl
private theorem b20221d : Slice 0x20221d [0x83, 0xf9, 0x03] := by constructor; decide; decide; kernel_rfl
private theorem b202220 : Slice 0x202220 [0x74, 0x54] := by constructor; decide; decide; kernel_rfl
private theorem b202222 : Slice 0x202222 [0x83, 0xf9, 0x04] := by constructor; decide; decide; kernel_rfl
private theorem b202225 : Slice 0x202225 [0x0f, 0x85, 0x82, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20222b : Slice 0x20222b [0x8b, 0x04, 0xc5, 0x68, 0x1d, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202232 : Slice 0x202232 [0x48, 0x69, 0xc0, 0x18, 0x10, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202239 : Slice 0x202239 [0x8b, 0x88, 0x68, 0x29, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20223f : Slice 0x20223f [0xff, 0xc9] := by constructor; decide; decide; kernel_rfl
private theorem b202241 : Slice 0x202241 [0x89, 0x88, 0x68, 0x29, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b202247 : Slice 0x202247 [0x0b, 0x88, 0x64, 0x29, 0x21, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b20224d : Slice 0x20224d [0x75, 0x5e] := by constructor; decide; decide; kernel_rfl
private theorem b2022ad : Slice 0x2022ad [0xc7, 0x03, 0x00, 0x00, 0x00, 0x00] := by constructor; decide; decide; kernel_rfl
private theorem b2022b3 : Slice 0x2022b3 [0x48, 0x83, 0xc4, 0x08] := by constructor; decide; decide; kernel_rfl
private theorem b2022b7 : Slice 0x2022b7 [0x5b] := by constructor; decide; decide; kernel_rfl
private theorem b2022b8 : Slice 0x2022b8 [0x5d] := by constructor; decide; decide; kernel_rfl
private theorem b2022b9 : Slice 0x2022b9 [0xc3] := by constructor; decide; decide; kernel_rfl

private theorem ofileStoreMask (idx : Fin 128) (off n : Nat) (ho : off + n ≤ 24)
    (j : Nat) (hj : j < n) : OfileBytes idx (ofileAddr idx + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  have hb := ofileAddr_bounds idx
  have h1 := small_add (a := ofileAddr idx) (i := off) (by omega)
  have h2 := small_add (a := ofileAddr idx + BitVec.ofNat 64 off) (i := j) (by omega)
  unfold OfileBytes RangeMask
  omega

private structure OfileEntry (r : KernelRun) (k : Nat) (root : Word) (idx : Fin 128) : Prop where
  dest : Reached r (k + 5) root (if ofileRefs (r.state k).cpu.external idx = 0#32 then 0x2021ff else 0x2021f1)
  rax : reg (stage r (k + 5)) 0 = num idx.val + (num idx.val <<< 1) + 0
  rcx : reg (stage r (k + 5)) 1 = (ofileRefs (r.state k).cpu.external idx).setWidth 64
  keep : ∀ j, j ≠ 0 → j ≠ 1 → reg (stage r (k + 5)) j = reg (stage r k) j
  still : Still r k (k + 5)

private theorem ofile_put_entry (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val) :
    OfileEntry r k root idx := by
  have hi := idx.isLt
  have hb := ofileAddr_bounds idx
  have s0 := mov32RRStep o h 0xf8 rfl b2021e0
  have hra0 : reg (stage r (k + 1)) 0 = num idx.val :=
    s0.val.trans (by change (lo (stage r k) 7).setWidth 64 = _; rw [harg, ofNat32_setWidth64 (by omega)])
  have s1 := lea64Step o s0.dest 0x48 (by decide) 0 (.sib 0 (some 0) 1 .none) (by decide) rfl rfl b2021e2
  have hra1 : reg (stage r (k + 2)) 0 = num idx.val + (num idx.val <<< 1) + 0 :=
    s1.val.trans (by change reg (stage r (k + 1)) 0 + (reg (stage r (k + 1)) 0 <<< 1) + 0 = _; rw [hra0])
  have eq2 : (AddrMode.abs (some 0) 3 0x211d60).addr (stage r (k + 2)) (0x2021e6 + num (2 + 5)) =
      ofileAddr idx := by
    change (reg (stage r (k + 2)) 0 <<< 3) + (0x211d60#32).signExtend 64 = ofileAddr idx
    rw [hra1]; exact ofile_index_addr idx
  have live2 : LiveTables (r.state (k + 2)).cpu.external := live.flow (P := fun _ => False) (.plain (s0.still.trans s1.still))
  have s2 := load32LowStep o s1.dest 1 (.abs (some 0) 3 0x211d60) (by decide) rfl rfl b2021e6 eq2
    (live2.backed (by omega) (by omega))
  have hrefs2 : ofileRefs (r.state (k + 2)).cpu.external idx = ofileRefs (r.state k).cpu.external idx :=
    stillMemLoadEq (s0.still.trans s1.still) (ofileAddr idx) 32 (by omega)
  have hrcx2 : reg (stage r (k + 3)) 1 = (ofileRefs (r.state k).cpu.external idx).setWidth 64 :=
    s2.val.trans (by rw [num_word_eq_memLoad32]; exact congrArg (BitVec.setWidth 64) hrefs2)
  obtain ⟨s3, hf3⟩ := test32SelfStep o s2.dest 0xc9 rfl rfl b2021ed
  have hzf3 : cc (stage r (k + 4)) 4 = decide (ofileRefs (r.state k).cpu.external idx = 0#32) := by
    rw [hf3]; change decide ((reg (stage r (k + 3)) 1).setWidth 32 = 0#32) = _
    rw [hrcx2, lo_of_setWidth64]
  have s4 := cond8 o s3.dest 4 0x0e (decide (ofileRefs (r.state k).cpu.external idx = 0#32)) hzf3
    b2021ef (by decide)
  have hdest : Reached r (k + 5) root
      (if ofileRefs (r.state k).cpu.external idx = 0#32 then 0x2021ff else 0x2021f1) := by
    have hd := s4.dest
    by_cases hz : ofileRefs (r.state k).cpu.external idx = 0#32
    · rw [decide_eq_true hz] at hd; rw [ite_eq_left hz]; exact hd
    · rw [decide_eq_false hz] at hd; rw [ite_eq_right hz]; exact hd
  refine ⟨hdest, ?_, ?_, ?_, (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans s4.still⟩
  · rw [s4.regs, s3.regs, s2.other 0 (by decide), hra1]
  · rw [s4.regs, s3.regs, hrcx2]
  · intro j j0 j1
    rw [s4.regs, s3.regs, s2.other j j1, s1.other j j0, s0.other j j0]

private structure OfileDec (r : KernelRun) (k : Nat) (root : Word) (idx : Fin 128) : Prop where
  dest : Reached r (k + 9) root (if ofileRefs (r.state k).cpu.external idx = 1#32 then 0x202200 else 0x2021ff)
  rax : reg (stage r (k + 9)) 0 = num idx.val + (num idx.val <<< 1) + 0
  keep : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → reg (stage r (k + 9)) j = reg (stage r k) j
  flow : Flow r k (k + 9) (OfileBytes idx)
  refs : ofileRefs (r.state (k + 9)).cpu.external idx = ofileRefs (r.state k).cpu.external idx - 1
  kind : ofileKind (r.state (k + 9)).cpu.external idx = ofileKind (r.state k).cpu.external idx
  link : ofileIdx (r.state (k + 9)).cpu.external idx = ofileIdx (r.state k).cpu.external idx

private theorem ofile_put_step_dec (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val)
    (hpos : ofileRefs (r.state k).cpu.external idx ≠ 0#32) :
    OfileDec r k root idx := by
  have hb := ofileAddr_bounds idx
  have e := ofile_put_entry o h live harg
  have hd5 : Reached r (k + 5) root 0x2021f1 := by simpa [hpos] using e.dest
  have s5 := lea64Step o hd5 0x48 (by decide) 2 (.abs (some 0) 3 0x211d60) (by decide) rfl rfl b2021f1
  have hrdx6 : reg (stage r (k + 6)) 2 = ofileAddr idx :=
    s5.val.trans (by change (reg (stage r (k + 5)) 0 <<< 3) + (0x211d60#32).signExtend 64 = _; rw [e.rax]; exact ofile_index_addr idx)
  obtain ⟨s6, hf6⟩ := dec32Step o s5.dest 0xc9 rfl rfl b2021f9
  have hrcx7 : lo (stage r (k + 7)) 1 = ofileRefs (r.state k).cpu.external idx - 1 := by
    have hv : reg (stage r (k + 7)) 1 = (lo (stage r (k + 6)) 1 - 1).setWidth 64 := s6.val
    unfold lo; rw [hv, lo_of_setWidth64]
    unfold lo; rw [s5.other 1 (by decide), e.rcx, lo_of_setWidth64]
  have hzf7 : cc (stage r (k + 7)) 4 = decide (ofileRefs (r.state k).cpu.external idx = 1#32) := by
    rw [cc, hf6]; change condHolds 4 (decSpec _ (lo (stage r (k + 6)) 1)).2 = _
    rw [decSpec_zf]
    have hlo6 : lo (stage r (k + 6)) 1 = ofileRefs (r.state k).cpu.external idx := by
      unfold lo; rw [s5.other 1 (by decide), e.rcx, lo_of_setWidth64]
    rw [hlo6]
    by_cases h1 : ofileRefs (r.state k).cpu.external idx = 1#32
    · rw [h1]; decide
    · rw [decide_eq_false h1, decide_eq_false]
      intro hsub
      exact h1 (by have h := congrArg (· + 1) hsub; rw [BitVec.sub_add_cancel] at h; exact h.trans (by decide))
  have live7 : LiveTables (r.state (k + 7)).cpu.external :=
    live.flow (P := fun _ => False) (.plain ((e.still.trans s5.still).trans s6.still))
  have eq7 : (AddrMode.base 2 .none).addr (stage r (k + 7)) (0x2021fb + num (2 + 0)) = ofileAddr idx := by
    change reg (stage r (k + 7)) 2 + 0 = ofileAddr idx
    rw [s6.other 2 (by decide), hrdx6]; exact BitVec.add_zero _
  obtain ⟨hr8, hregs8, hfl8, hflow8, hafter8⟩ := store32LowStep (P := OfileBytes idx) o s6.dest 1
    (.base 2 .none) (by decide) rfl rfl b2021fb eq7
    (live7.writable (by omega) (by omega)) (by omega) (fun j hj => by
      have := ofileStoreMask idx 0 4 (by decide) j hj
      simpa [BitVec.add_zero] using this)
  have hzf8 : cc (stage r (k + 8)) 4 = decide (ofileRefs (r.state k).cpu.external idx = 1#32) := by
    rw [cc, hfl8]; exact hzf7
  have s8 := cond8 o hr8 4 0x01 (decide (ofileRefs (r.state k).cpu.external idx = 1#32)) hzf8
    b2021fd (by decide)
  have hd9 : Reached r (k + 9) root
      (if ofileRefs (r.state k).cpu.external idx = 1#32 then 0x202200 else 0x2021ff) := by
    have hd := s8.dest
    by_cases h1 : ofileRefs (r.state k).cpu.external idx = 1#32
    · rw [decide_eq_true h1] at hd; rw [ite_eq_left h1]; exact hd
    · rw [decide_eq_false h1] at hd; rw [ite_eq_right h1]; exact hd
  have flPre : Flow r k (k + 7) (OfileBytes idx) := Flow.plain ((e.still.trans s5.still).trans s6.still)
  have flAll : Flow r k (k + 9) (OfileBytes idx) := (flPre.trans hflow8).trans (.plain s8.still)
  have hrefs8 : ofileRefs (r.state (k + 8)).cpu.external idx = ofileRefs (r.state k).cpu.external idx - 1 := by
    unfold ofileRefs
    have := memLoad_after_store_self hafter8 (by omega) (by decide) (by decide)
    rw [this]; exact hrcx7
  have hrefs9 : ofileRefs (r.state (k + 9)).cpu.external idx = ofileRefs (r.state k).cpu.external idx - 1 := by
    unfold ofileRefs
    rw [stillMemLoadEq s8.still (ofileAddr idx) 32 (by omega)]
    exact hrefs8
  have hkind9 : ofileKind (r.state (k + 9)).cpu.external idx = ofileKind (r.state k).cpu.external idx := by
    unfold ofileKind
    rw [stillMemLoadEq s8.still (ofileAddr idx + 4) 32 (by rw [ofile4_toNat]; omega)]
    rw [memLoad_after_store_disjoint 32 hafter8 (by rw [ofile4_toNat]; omega) (by omega)
      (.inr (by rw [ofile4_toNat]; omega))]
    exact stillMemLoadEq ((e.still.trans s5.still).trans s6.still)
      (ofileAddr idx + 4) 32 (by rw [ofile4_toNat]; omega)
  have hlink9 : ofileIdx (r.state (k + 9)).cpu.external idx = ofileIdx (r.state k).cpu.external idx := by
    unfold ofileIdx
    rw [stillMemLoadEq s8.still (ofileAddr idx + 8) 32 (by rw [ofile8_toNat]; omega)]
    rw [memLoad_after_store_disjoint 32 hafter8 (by rw [ofile8_toNat]; omega) (by omega)
      (.inr (by rw [ofile8_toNat]; omega))]
    exact stillMemLoadEq ((e.still.trans s5.still).trans s6.still)
      (ofileAddr idx + 8) 32 (by rw [ofile8_toNat]; omega)
  refine ⟨hd9, ?_, ?_, flAll, hrefs9, hkind9, hlink9⟩
  · rw [s8.regs, hregs8, s6.other 0 (by decide), s5.other 0 (by decide), e.rax]
  · intro j j0 j1 j2
    rw [s8.regs, hregs8, s6.other j j1, s5.other j j2, e.keep j j0 j1]

private structure OfileSlowStart (r : KernelRun) (k : Nat) (root ret sp : Word) (idx : Fin 128) : Prop where
  dest : Reached r (k + 18) root 0x20221d
  rax : reg (stage r (k + 18)) 0 = num idx.val + (num idx.val <<< 1) + 0
  rcx : reg (stage r (k + 18)) 1 = (ofileKind (r.state k).cpu.external idx).setWidth 64
  rbx : reg (stage r (k + 18)) 3 = ofileAddr idx + 4
  rsp : reg (stage r (k + 18)) 4 = sp - 24
  saved : Words (r.state (k + 18)).cpu.external (sp - 16)
    [reg (stage r k) 3, reg (stage r k) 5, ret]
  keepHigh : ∀ j, callee j → j ≠ 3 → j ≠ 4 → j ≠ 5 → reg (stage r (k + 18)) j = reg (stage r k) j
  flow : Flow r k (k + 18) (fun x => StackPart sp x ∨ OfileBytes idx x)
  refs : ofileRefs (r.state (k + 18)).cpu.external idx = 0#32
  link : ofileIdx (r.state (k + 18)).cpu.external idx = ofileIdx (r.state k).cpu.external idx

private theorem ofile_put_slow_start (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp 3)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val)
    (hone : ofileRefs (r.state k).cpu.external idx = 1#32)
    (hnotFile : ofileKind (r.state k).cpu.external idx ≠ 1#32 ∧
                ofileKind (r.state k).cpu.external idx ≠ 2#32) :
    OfileSlowStart r k root ret sp idx := by
  have hb := ofileAddr_bounds idx
  have d := ofile_put_step_dec o h live harg (by rw [hone]; decide)
  have hd9 : Reached r (k + 9) root 0x202200 := by simpa [hone] using d.dest
  have hsp9 : reg (stage r (k + 9)) 4 = sp := (d.keep 4 (by decide) (by decide) (by decide)).trans hsp
  have hrbp9 : reg (stage r (k + 9)) 5 = reg (stage r k) 5 := d.keep 5 (by decide) (by decide) (by decide)
  have hrbx9 : reg (stage r (k + 9)) 3 = reg (stage r k) 3 := d.keep 3 (by decide) (by decide) (by decide)
  have hret9 : Contains (r.state (k + 9)).cpu.external sp ret :=
    flowContains d.flow hret fun j hj ho => by
      have := hret.lo; have := hret.hi; have := small_add (a := sp) (i := j) (by omega)
      unfold OfileBytes RangeMask at ho; omega
  have hsp9Space : Space (r.state (k + 9)).cpu.external sp 3 := flowSpace d.flow hspace
  have stk0 : Stack r (k + 9) 3 [ret] := by
    refine ⟨?_, ?_, True.intro⟩
    · rw [hsp9]; exact hsp9Space
    · rw [hsp9]; exact hret9
  have p0 := push o hd9 rfl stk0.free.fst 0x55 (by unfold PushOpcode; decide) b202200
  have stk1 := stk0.push p0
  have fl0 : Flow r (k + 9) (k + 10) (StackPart sp) := pushFlow p0 (by rw [hsp9]; exact Nat.le_refl _)
  have le10 : (reg (stage r (k + 10)) 4).toNat ≤ sp.toNat := by
    rw [p0.ptr, hsp9]; exact sub8_le hsp9Space.fst (Nat.le_refl _)
  have hd10 : Reached r (k + 10) root 0x202201 := p0.dest
  have p1 := mov64RRStep o hd10 0x48 0xe5 (by decide) rfl b202201
  have stk2 := stk1.still p1.still (p1.other 4 (by decide))
  have le11 : (reg (stage r (k + 11)) 4).toNat ≤ sp.toNat := by
    rw [p1.other 4 (by decide)]; exact le10
  have hd11 : Reached r (k + 11) root 0x202204 := p1.dest
  have p2 := push o hd11 rfl stk2.free.fst 0x53 (by unfold PushOpcode; decide) b202204
  have stk3 := stk2.push p2
  have fl2 : Flow r (k + 11) (k + 12) (StackPart sp) := pushFlow p2 le11
  have le12 : (reg (stage r (k + 12)) 4).toNat ≤ sp.toNat := by
    rw [p2.ptr]; exact sub8_le stk2.free.fst le11
  have hd12 : Reached r (k + 12) root 0x202205 := p2.dest
  have p3 := push o hd12 rfl stk3.free.fst 0x50 (by unfold PushOpcode; decide) b202205
  have stk4 := stk3.push p3
  have fl3 : Flow r (k + 12) (k + 13) (StackPart sp) := pushFlow p3 le12
  have flP : Flow r (k + 9) (k + 13) (StackPart sp) :=
    ((fl0.trans (.plain p1.still)).trans fl2).trans fl3
  have hrsp13 : reg (stage r (k + 13)) 4 = sp - 24 := by
    rw [p3.ptr, p2.ptr, p1.other 4 (by decide), p0.ptr, hsp9]
    apply BitVec.eq_of_toNat_eq
    have c1 := sub8Bound hsp9Space.fst
    have c2 := sub8Bound hsp9Space.rest.fst
    have c3 := sub8Bound hsp9Space.rest.rest.fst
    have hlo3 := hsp9Space.rest.rest.fst.lo
    have hhi := hret.hi
    rw [sub8_toNat (by omega), sub8_toNat (by omega), sub8_toNat (by omega),
      sub_word_toNat (by change 24 ≤ sp.toNat; omega)]
    change sp.toNat - 8 - 8 - 8 = sp.toNat - 24
    omega
  have hrax13 : reg (stage r (k + 13)) 0 = num idx.val + (num idx.val <<< 1) + 0 := by
    rw [p3.regs 0 (by decide), p2.regs 0 (by decide), p1.other 0 (by decide), p0.regs 0 (by decide), d.rax]
  have hrbx11 : reg (stage r (k + 11)) 3 = reg (stage r k) 3 := by
    rw [p1.other 3 (by decide), p0.regs 3 (by decide), hrbx9]
  have hsaved13 : Words (r.state (k + 13)).cpu.external (sp - 16)
      [reg (stage r k) 3, reg (stage r k) 5, ret] := by
    have w4 := stk4.words
    rw [hrsp13] at w4
    have hstep : sp - 24 + 8 = sp - 16 := by
      have c1 := sub8Bound hsp9Space.fst
      have c2 := sub8Bound hsp9Space.rest.fst
      have c3 := sub8Bound hsp9Space.rest.rest.fst
      have hlo3 := hsp9Space.rest.rest.fst.lo; have hhi := hret.hi
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, sub_word_toNat (by change 24 ≤ sp.toNat; omega),
        sub_word_toNat (by change 16 ≤ sp.toNat; omega)]
      change (sp.toNat - 24 + 8) % 2^64 = sp.toNat - 16
      omega
    have wr := w4.rest
    rw [hstep] at wr
    change Words (r.state (k + 13)).cpu.external (sp - 16)
      [reg (stage r (k + 11)) 3, reg (stage r (k + 9)) 5, ret] at wr
    rw [hrbx11, hrbp9] at wr
    exact wr
  have hd13 : Reached r (k + 13) root 0x202206 := p3.dest
  have s13 := lea64Step o hd13 0x48 (by decide) 3 (.abs (some 0) 3 0x211d64) (by decide) rfl rfl b202206
  have hrbx14 : reg (stage r (k + 14)) 3 = ofileAddr idx + 4 :=
    s13.val.trans (by change (reg (stage r (k + 13)) 0 <<< 3) + (0x211d64#32).signExtend 64 = _; rw [hrax13]; exact ofile_kind_addr idx)
  have eq14 : (AddrMode.abs (some 0) 3 0x211d64).addr (stage r (k + 14)) (0x20220e + num (2 + 5)) =
      ofileAddr idx + 4 := by
    change (reg (stage r (k + 14)) 0 <<< 3) + (0x211d64#32).signExtend 64 = _
    rw [s13.other 0 (by decide), hrax13]; exact ofile_kind_addr idx
  have flTo14 : Flow r k (k + 14) (fun x => StackPart sp x ∨ OfileBytes idx x) :=
    ((d.flow.allow fun _ => Or.inr).trans (flP.allow fun _ => Or.inl)).trans (.plain s13.still)
  have live14 : LiveTables (r.state (k + 14)).cpu.external := live.flow flTo14
  have hd14 : Reached r (k + 14) root 0x20220e := s13.dest
  have s14 := load32LowStep o hd14 1 (.abs (some 0) 3 0x211d64) (by decide) rfl rfl b20220e eq14
    (live14.backed (by rw [ofile4_toNat]; omega) (by rw [ofile4_toNat]; omega))
  have hkind14 : ofileKind (r.state (k + 14)).cpu.external idx = ofileKind (r.state k).cpu.external idx := by
    unfold ofileKind
    rw [flowMemLoadEq (flP.trans (.plain s13.still)) (ofileAddr idx + 4) 32
      (by rw [ofile4_toNat]; omega) (fun j hj hs => by
        have := hs.1
        have h1 := ofile4_toNat idx
        have h2 := small_add (a := ofileAddr idx + 4) (i := j) (by omega); omega)]
    exact d.kind
  have hrcx15 : reg (stage r (k + 15)) 1 = (ofileKind (r.state k).cpu.external idx).setWidth 64 :=
    s14.val.trans (by rw [num_word_eq_memLoad32]; exact congrArg (BitVec.setWidth 64) hkind14)
  have hd15 : Reached r (k + 15) root 0x202215 := s14.dest
  have s15 := lea32Step o hd15 2 (.base 1 (.d8 0xff)) (by decide) rfl rfl b202215
  have hrdx16 : lo (stage r (k + 16)) 2 = ofileKind (r.state k).cpu.external idx + 0xffffffff#32 := by
    have hv : reg (stage r (k + 16)) 2 = ((reg (stage r (k + 15)) 1 + (0xff#8).signExtend 64).setWidth 32).setWidth 64 := s15.val
    unfold lo; rw [hv, lo_of_setWidth64, hrcx15]
    apply BitVec.eq_of_toNat_eq
    have hk := (ofileKind (r.state k).cpu.external idx).isLt
    have hse : ((0xff#8).signExtend 64).toNat = 18446744073709551615 := by
      have h1 : ((0xff#8).signExtend 64).toInt = (0xff#8).toInt := BitVec.toInt_signExtend_of_le (by decide)
      have h2 : (0xff#8).toInt = -1 := by decide
      rw [h2, BitVec.toInt_eq_toNat_cond] at h1
      have hlt := ((0xff#8).signExtend 64).isLt
      by_cases hc : 2 * ((0xff#8).signExtend 64).toNat < 2^64
      · rw [ite_eq_left hc] at h1; omega
      · rw [ite_eq_right hc] at h1; omega
    have hff : (0xffffffff#32).toNat = 4294967295 := rfl
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_add,
      hse, hff, Nat.mod_eq_of_lt (by omega : (ofileKind (r.state k).cpu.external idx).toNat < 2^64)]
    by_cases hz : (ofileKind (r.state k).cpu.external idx).toNat = 0
    · rw [hz]
    · have h1 : (ofileKind (r.state k).cpu.external idx).toNat + 18446744073709551615 =
          ((ofileKind (r.state k).cpu.external idx).toNat - 1) + 2^64 := by omega
      have h2 : (ofileKind (r.state k).cpu.external idx).toNat + 4294967295 =
          ((ofileKind (r.state k).cpu.external idx).toNat - 1) + 2^32 := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : (ofileKind (r.state k).cpu.external idx).toNat - 1 < 2^64)]
  have hd16 : Reached r (k + 16) root 0x202218 := s15.dest
  obtain ⟨s16, hf16⟩ := cmp32Imm8Step o hd16 0xfa 2 rfl rfl b202218
  have hcf17 : cc (stage r (k + 17)) 2 = false := by
    rw [cc, hf16]; change condHolds 2 (cmpSpec (lo (stage r (k + 16)) 2) ((2#8).signExtend 32)) = false
    rw [hrdx16, ofile_kind_file_cond]
    exact decide_eq_false (fun h => h.elim hnotFile.1 hnotFile.2)
  have hd17 : Reached r (k + 17) root 0x20221b := s16.dest
  have s17 := cond8 o hd17 2 0x3e false hcf17 b20221b (by decide)
  have st13_18 : Still r (k + 13) (k + 18) :=
    ((s13.still.trans s14.still).trans (s15.still.trans s16.still)).trans s17.still
  have fl18 : Flow r k (k + 18) (fun x => StackPart sp x ∨ OfileBytes idx x) :=
    ((d.flow.allow fun _ => Or.inr).trans (flP.allow fun _ => Or.inl)).trans (.plain st13_18)
  refine ⟨s17.dest, ?_, ?_, ?_, ?_, hsaved13.above (.plain st13_18.frame), ?_, fl18, ?_, ?_⟩
  · rw [s17.regs, s16.regs, s15.other 0 (by decide), s14.other 0 (by decide), s13.other 0 (by decide), hrax13]
  · rw [s17.regs, s16.regs, s15.other 1 (by decide), hrcx15]
  · rw [s17.regs, s16.regs, s15.other 3 (by decide), s14.other 3 (by decide), hrbx14]
  · rw [s17.regs, s16.regs, s15.other 4 (by decide), s14.other 4 (by decide), s13.other 4 (by decide), hrsp13]
  · intro j hc j3 j4 j5
    have j0 : j ≠ 0 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j1 : j ≠ 1 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have j2 : j ≠ 2 := by rw [callee_saved_mem] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [s17.regs, s16.regs, s15.other j j2, s14.other j j1, s13.other j j3,
      p3.regs j j4, p2.regs j j4, p1.other j j5, p0.regs j j4, d.keep j j0 j1 j2]
  · unfold ofileRefs
    rw [flowMemLoadEq (flP.trans (.plain st13_18)) (ofileAddr idx) 32 (by omega) (fun j hj hs => by
      have := hs.1; have := small_add (a := ofileAddr idx) (i := j) (by omega); omega)]
    change ofileRefs (r.state (k + 9)).cpu.external idx = 0#32
    rw [d.refs, hone]; rfl
  · unfold ofileIdx
    rw [flowMemLoadEq (flP.trans (.plain st13_18)) (ofileAddr idx + 8) 32
      (by rw [ofile8_toNat]; omega) (fun j hj hs => by
        have := hs.1; have h1 := ofile8_toNat idx
        have h2 := small_add (a := ofileAddr idx + 8) (i := j) (by omega); omega)]
    exact d.link

private theorem ofile_put_epilogue (o : Ordinary r) (h : Reached r k root 0x2022ad)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128} {rbx0 rbp0 : Word}
    (hrbx : reg (stage r k) 3 = ofileAddr idx + 4)
    (hrsp : reg (stage r k) 4 = sp - 24)
    (hsp_lo : 0x1200000 + 24 ≤ sp.toNat) (hsp_hi : sp.toNat + 8 ≤ 0x1600000)
    (hsaved : Words (r.state k).cpu.external (sp - 16) [rbx0, rbp0, ret])
    (hlow : ret.toNat < 2^32) :
    Reached r (k + 5) root ret ∧
    reg (stage r (k + 5)) 4 = sp + 8 ∧
    reg (stage r (k + 5)) 3 = rbx0 ∧
    reg (stage r (k + 5)) 5 = rbp0 ∧
    (∀ j, j ≠ 3 → j ≠ 4 → j ≠ 5 → reg (stage r (k + 5)) j = reg (stage r k) j) ∧
    Flow r k (k + 5) (OfileBytes idx) ∧
    ofileKind (r.state (k + 5)).cpu.external idx = 0#32 ∧
    (∀ x : Word, x.toNat < 0x1600000 →
      (r.state (k + 5)).cpu.external[x]? =
      (memStore (r.state k).cpu.external (ofileAddr idx + 4) 0#32)[x]?) := by
  have hb := ofileAddr_bounds idx
  have ha4 : (ofileAddr idx + 4).toNat = (ofileAddr idx).toNat + 4 := ofile4_toNat idx
  have eq0 : (AddrMode.base 3 .none).addr (stage r k) (0x2022ad + num (6 + 0)) = ofileAddr idx + 4 := by
    change reg (stage r k) 3 + 0 = ofileAddr idx + 4
    rw [hrbx]; exact BitVec.add_zero _
  obtain ⟨hr1, hregs1, hflow1, hafter1⟩ := store32ImmStep (P := OfileBytes idx) o h
    (.base 3 .none) (by decide) rfl rfl 0#32 b2022ad eq0
    (live.writable (by omega) (by omega)) (by omega)
    (fun j hj => ofileStoreMask idx 4 4 (by decide) j hj)
  have s1 := add64Imm8Step o hr1 0x48 0xc4 8 (by decide) rfl rfl b2022b3
  have hrsp2 : reg (stage r (k + 2)) 4 = sp - 16 :=
    s1.val.trans (by
      change reg (stage r (k + 1)) 4 + (8#8).signExtend 64 = sp - 16
      rw [hregs1 4, hrsp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, sub_word_toNat (by change 24 ≤ sp.toNat; omega),
        sub_word_toNat (by change 16 ≤ sp.toNat; omega)]
      change (sp.toNat - 24 + 8) % 2^64 = sp.toNat - 16
      omega)
  have fl02 : Flow r k (k + 2) (OfileBytes idx) := hflow1.trans (.plain s1.still)
  have hsp16 : (sp - 16).toNat = sp.toNat - 16 := sub_word_toNat (by change 16 ≤ sp.toNat; omega)
  have hsp8 : (sp - 8).toNat = sp.toNat - 8 := sub_word_toNat (by change 8 ≤ sp.toNat; omega)
  have hadd16 : sp - 16 + 8 = sp - 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hsp16, hsp8]; change (sp.toNat - 16 + 8) % 2^64 = sp.toNat - 8; omega
  have hadd8 : sp - 8 + 8 = sp := BitVec.sub_add_cancel sp 8
  have hsaved2 : Words (r.state (k + 2)).cpu.external (sp - 16) [rbx0, rbp0, ret] := by
    have keepC : ∀ a w, Contains (r.state k).cpu.external a w →
        Contains (r.state (k + 2)).cpu.external a w := fun a w hc =>
      flowContains fl02 hc fun j hj ho => by
        have := hc.lo; have := hc.hi; have := small_add (a := a) (i := j) (by omega)
        unfold OfileBytes RangeMask at ho; omega
    exact ⟨keepC _ _ hsaved.1, keepC _ _ hsaved.2.1, keepC _ _ hsaved.2.2.1, True.intro⟩
  have s2 := pop o s1.dest hrsp2 hsaved2.1 0x5b (by unfold PopOpcode; decide) (by decide) b2022b7
  have hrsp3 : reg (stage r (k + 3)) 4 = sp - 8 := s2.ptr.trans hadd16
  have hrbpC3 : Contains (r.state (k + 3)).cpu.external (sp - 8) rbp0 := by
    have := hsaved2.2.1.move s2.below; rwa [hadd16] at this
  have s3 := pop o s2.dest hrsp3 hrbpC3 0x5d (by unfold PopOpcode; decide) (by decide) b2022b8
  have hrsp4 : reg (stage r (k + 4)) 4 = sp := s3.ptr.trans hadd8
  have hretC4 : Contains (r.state (k + 4)).cpu.external sp ret := by
    have := (hsaved2.2.2.1.move s2.below).move s3.below
    rw [hadd16, hadd8] at this; exact this
  have s4 := leave o s3.dest hrsp4 hretC4 hlow b2022b9
  have st15 : Still r (k + 1) (k + 5) := ((s1.still.trans s2.still).trans s3.still).trans s4.still
  refine ⟨s4.dest, s4.val, ?_, ?_, ?_, hflow1.trans (.plain st15), ?_, ?_⟩
  · exact (s4.other 3 (by decide)).trans ((s3.regs 3 (by decide) (by decide)).trans s2.val)
  · exact (s4.other 5 (by decide)).trans s3.val
  · intro j j3 j4 j5
    rw [s4.other j j4, s3.regs j j5 j4, s2.regs j j3 j4, s1.other j j4, hregs1 j]
  · unfold ofileKind
    rw [stillMemLoadEq st15 (ofileAddr idx + 4) 32 (by omega)]
    exact memLoad_after_store_self hafter1 (by omega) (by decide) (by decide)
  · intro x xlo
    rw [st15.frame x xlo, hafter1 x xlo]

def WriterBytes (p : Fin 16) (x : Word) := RangeMask (pipeAddr p + 8) 4 x

structure WriterDrop (r : KernelRun) (k : Nat) (root : Word) (p : Fin 16) : Prop where
  site : Reached r k root 0x202241
  before : pipeWriters (r.state k).cpu.external p = 1
  after : pipeWriters (r.state (k+1)).cpu.external p = 0
  readers : pipeReaders (r.state (k+1)).cpu.external p = 1

private theorem putWriterFlow (o : Ordinary r) (h : Reached r k root 0x2021e0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp 3) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {idx : Fin 128} {p : Fin 16}
    (harg : lo (stage r k) 7 = BitVec.ofNat 32 idx.val)
    (hone : ofileRefs (r.state k).cpu.external idx = 1#32)
    (hkind : ofileKind (r.state k).cpu.external idx = 4#32)
    (hp : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 p.val)
    (rd : pipeReaders (r.state k).cpu.external p = 1)
    (wr : pipeWriters (r.state k).cpu.external p = 1) :
    Flow r k (k + 34) (fun x => StackPart sp x ∨ OfileBytes idx x ∨ WriterBytes p x) ∧
    WriterDrop r (k+26) root p := by
  have hb := ofileAddr_bounds idx
  have hpb := pipeAddr_bounds p
  have hpLt := p.isLt
  have sl := ofile_put_slow_start o h hsp hret hspace live harg hone
    ⟨by rw [hkind]; decide, by rw [hkind]; decide⟩
  have hlo18 : lo (stage r (k + 18)) 1 = 4#32 := by
    unfold lo; rw [sl.rcx, hkind, lo_of_setWidth64]
  obtain ⟨s18, hf18⟩ := cmp32Imm8Step o sl.dest 0xf9 3 rfl rfl b20221d
  have hzf19 : cc (stage r (k + 19)) 4 = false := by
    rw [cc, hf18]; change (cmpSpec (lo (stage r (k + 18)) 1) 3#32).ZF = false
    rw [hlo18]; decide
  have s19 := cond8 o s18.dest 4 0x54 false hzf19 b202220 (by decide)
  obtain ⟨s20, hf20⟩ := cmp32Imm8Step o s19.dest 0xf9 4 rfl rfl b202222
  have hnz21 : cc (stage r (k + 21)) 5 = false := by
    rw [cc, hf20, condHolds_5]
    change (!(cmpSpec (lo (stage r (k + 20)) 1) 4#32).ZF) = false
    have hlo20 : lo (stage r (k + 20)) 1 = 4#32 := by
      unfold lo; rw [s19.regs, s18.regs, sl.rcx, hkind, lo_of_setWidth64]
    rw [hlo20]; decide
  have s21 := cond32 o s20.dest 5 0x82 false hnz21 b202225 (by decide)
  have st18_22 : Still r (k + 18) (k + 22) := (s18.still.trans s19.still).trans (s20.still.trans s21.still)
  have fl22 : Flow r k (k + 22) (fun x => StackPart sp x ∨ OfileBytes idx x) :=
    sl.flow.trans (.plain st18_22)
  have live22 : LiveTables (r.state (k + 22)).cpu.external := live.flow fl22
  have eq22 : (AddrMode.abs (some 0) 3 0x211d68).addr (stage r (k + 22)) (0x20222b + num (2 + 5)) =
      ofileAddr idx + 8 := by
    change (reg (stage r (k + 22)) 0 <<< 3) + (0x211d68#32).signExtend 64 = _
    rw [s21.regs, s20.regs, s19.regs, s18.regs, sl.rax]; exact ofile_link_addr idx
  have s22 := load32LowStep o s21.dest 0 (.abs (some 0) 3 0x211d68) (by decide) rfl rfl b20222b eq22
    (live22.backed (by rw [ofile8_toNat]; omega) (by rw [ofile8_toNat]; omega))
  have hrax23 : reg (stage r (k + 23)) 0 = num p.val := s22.val.trans (by
    rw [num_word_eq_memLoad32]
    have hlk : memLoad (r.state (k + 22)).cpu.external (ofileAddr idx + 8) 32 = BitVec.ofNat 32 p.val := by
      rw [stillMemLoadEq st18_22 (ofileAddr idx + 8) 32 (by rw [ofile8_toNat]; omega)]
      exact sl.link.trans hp
    rw [hlk, ofNat32_setWidth64 (by omega)])
  have s23 := imul64Imm32Step o s22.dest 0x48 0xc0 (by decide) rfl 0x1018 b202232
  have hrax24 : reg (stage r (k + 24)) 0 = num (4120 * p.val) :=
    s23.val.trans (by change BitVec.ofInt 64 ((reg (stage r (k + 23)) 0).toInt * _) = _; rw [hrax23]; exact pipe_imul_stride p)
  have st18_24 : Still r (k + 18) (k + 24) := st18_22.trans (s22.still.trans s23.still)
  have fl24 : Flow r k (k + 24) (fun x => StackPart sp x ∨ OfileBytes idx x) :=
    sl.flow.trans (.plain st18_24)
  have live24 : LiveTables (r.state (k + 24)).cpu.external := live.flow fl24
  have offPipe24 : ∀ off, off + 4 ≤ 4120 →
      memLoad (r.state (k + 24)).cpu.external (pipeAddr p + BitVec.ofNat 64 off) 32 =
      memLoad (r.state k).cpu.external (pipeAddr p + BitVec.ofNat 64 off) 32 := fun off ho =>
    flowMemLoadEq fl24 (pipeAddr p + BitVec.ofNat 64 off) 32
      (by rw [small_add (by omega)]; omega) (fun j hj h => by
        have h1 := small_add (a := pipeAddr p) (i := off) (by omega)
        have h2 := small_add (a := pipeAddr p + BitVec.ofNat 64 off) (i := j) (by omega)
        rcases h with hs | hob
        · have := hs.1; omega
        · unfold OfileBytes RangeMask at hob; omega)
  have eq24 : (AddrMode.base 0 (.d32 0x212968)).addr (stage r (k + 24)) (0x202239 + num (2 + 4)) =
      pipeAddr p + 8 := by
    change reg (stage r (k + 24)) 0 + (0x212968#32).signExtend 64 = pipeAddr p + 8
    rw [hrax24]; exact pipe_field_addr p 8 (by decide)
  have s24 := load32LowStep o s23.dest 1 (.base 0 (.d32 0x212968)) (by decide) rfl rfl b202239 eq24
    (live24.backed (by rw [pipe8_toNat]; omega) (by rw [pipe8_toNat]; omega))
  have hrcx25 : lo (stage r (k + 25)) 1 = pipeWriters (r.state k).cpu.external p := by
    have hv : reg (stage r (k + 25)) 1 = num (ramReadU32 (r.state (k + 24)).cpu.external (pipeAddr p + 8)).toNat := s24.val
    unfold lo; rw [hv, num_word_eq_memLoad32, lo_of_setWidth64]
    exact offPipe24 8 (by decide)
  obtain ⟨s25, _⟩ := dec32Step o s24.dest 0xc9 rfl rfl b20223f
  have hrcx26 : lo (stage r (k + 26)) 1 = pipeWriters (r.state k).cpu.external p - 1 := by
    have hv : reg (stage r (k + 26)) 1 = (lo (stage r (k + 25)) 1 - 1).setWidth 64 := s25.val
    unfold lo; rw [hv, lo_of_setWidth64, hrcx25]
  have st18_26 : Still r (k + 18) (k + 26) := st18_24.trans (s24.still.trans s25.still)
  have fl26 : Flow r k (k + 26) (fun x => StackPart sp x ∨ OfileBytes idx x) :=
    sl.flow.trans (.plain st18_26)
  have live26 : LiveTables (r.state (k + 26)).cpu.external := live.flow fl26
  have hrax26 : reg (stage r (k + 26)) 0 = num (4120 * p.val) := by
    rw [s25.other 0 (by decide), s24.other 0 (by decide), hrax24]
  have eq26 : (AddrMode.base 0 (.d32 0x212968)).addr (stage r (k + 26)) (0x202241 + num (2 + 4)) =
      pipeAddr p + 8 := by
    change reg (stage r (k + 26)) 0 + (0x212968#32).signExtend 64 = pipeAddr p + 8
    rw [hrax26]; exact pipe_field_addr p 8 (by decide)
  obtain ⟨hr27, hregs27, _, hflow27, hafter27⟩ := store32LowStep (P := WriterBytes p) o s25.dest 1
    (.base 0 (.d32 0x212968)) (by decide) rfl rfl b202241 eq26
    (live26.writable (by rw [pipe8_toNat]; omega) (by rw [pipe8_toNat]; omega))
    (by rw [pipe8_toNat]; omega) (fun j hj => by
      have ha := small_add (a := pipeAddr p + 8) (i := j) (by rw [pipe8_toNat]; omega)
      unfold WriterBytes RangeMask
      omega)
  have hwr27 : pipeWriters (r.state (k + 27)).cpu.external p = pipeWriters (r.state k).cpu.external p - 1 := by
    unfold pipeWriters
    rw [memLoad_after_store_self hafter27 (by rw [pipe8_toNat]; omega) (by decide) (by decide)]
    exact hrcx26
  have hrd27 : pipeReaders (r.state (k + 27)).cpu.external p = pipeReaders (r.state k).cpu.external p := by
    unfold pipeReaders
    rw [memLoad_after_store_disjoint 32 hafter27 (by rw [pipe4_toNat]; omega)
      (by rw [pipe8_toNat]; omega) (.inl (by rw [pipe4_toNat, pipe8_toNat]; omega))]
    exact (stillMemLoadEq (s24.still.trans s25.still) _ 32 (by rw [pipe4_toNat]; omega)).trans (offPipe24 4 (by decide))
  have live27 : LiveTables (r.state (k + 27)).cpu.external := live26.flow hflow27
  have eq27 : (AddrMode.base 0 (.d32 0x212964)).addr (stage r (k + 27)) (0x202247 + num (2 + 4)) =
      pipeAddr p + 4 := by
    change reg (stage r (k + 27)) 0 + (0x212964#32).signExtend 64 = pipeAddr p + 4
    rw [hregs27, hrax26]; exact pipe_field_addr p 4 (by decide)
  obtain ⟨s27, hzf28⟩ := or32MemStep o hr27 1 (.base 0 (.d32 0x212964)) (by decide) rfl rfl b202247 eq27
    (live27.backed (by rw [pipe4_toNat]; omega) (by rw [pipe4_toNat]; omega))
  have hne28 : cc (stage r (k + 28)) 5 =
      decide ((pipeWriters (r.state k).cpu.external p - 1 ||| pipeReaders (r.state k).cpu.external p) ≠ 0#32) := by
    rw [cc, condHolds_5, ← condHolds_4, ← cc, hzf28]
    have hlo27 : lo (stage r (k + 27)) 1 = pipeWriters (r.state k).cpu.external p - 1 := by
      unfold lo; rw [hregs27 1]; exact hrcx26
    change (!(decide (lo (stage r (k + 27)) 1 ||| pipeReaders (r.state (k + 27)).cpu.external p = 0#32))) = _
    rw [hlo27, hrd27]
    by_cases h0 : (pipeWriters (r.state k).cpu.external p - 1 ||| pipeReaders (r.state k).cpu.external p) = 0#32
    · rw [decide_eq_true h0, decide_eq_false (not_not_intro h0)]; rfl
    · rw [decide_eq_false h0, decide_eq_true h0]; rfl
  have s28 := cond8 o s27.dest 5 0x5e
    (decide ((pipeWriters (r.state k).cpu.external p - 1 ||| pipeReaders (r.state k).cpu.external p) ≠ 0#32))
    hne28 b20224d (by decide)
  have fl29 : Flow r k (k + 29) (fun x => StackPart sp x ∨ OfileBytes idx x ∨ WriterBytes p x) :=
    ((fl26.allow fun x hx => hx.elim Or.inl (fun h => .inr (.inl h))).trans
      (hflow27.allow fun _ => .inr ∘ Or.inr)).trans (.plain (s27.still.trans s28.still))
  have hsp_lo : 0x1200000 + 24 ≤ sp.toNat := by
    have := hspace.rest.rest.fst.lo
    have := sub8Bound hspace.fst; have := sub8Bound hspace.rest.fst; have := sub8Bound hspace.rest.rest.fst
    omega
  have keepSavedPipe : ∀ {u1 u2 : Nat}, Flow r u1 u2 (WriterBytes p) →
      Words (r.state u1).cpu.external (sp - 16) [reg (stage r k) 3, reg (stage r k) 5, ret] →
      Words (r.state u2).cpu.external (sp - 16) [reg (stage r k) 3, reg (stage r k) 5, ret] := by
    intro u1 u2 fl w
    have kc : ∀ a v, Contains (r.state u1).cpu.external a v → Contains (r.state u2).cpu.external a v :=
      fun a v hc => flowContains fl hc fun j hj hp => by
        have := hc.lo; have := hc.hi; have := small_add (a := a) (i := j) (by omega)
        have := pipe8_toNat p
        unfold WriterBytes RangeMask at hp; omega
    exact ⟨kc _ _ w.1, kc _ _ w.2.1, kc _ _ w.2.2.1, True.intro⟩
  have hsaved29 : Words (r.state (k + 29)).cpu.external (sp - 16)
      [reg (stage r k) 3, reg (stage r k) 5, ret] :=
    (keepSavedPipe hflow27 (sl.saved.above (.plain st18_26.frame))).above (.plain (s27.still.trans s28.still).frame)
  have hd29 : Reached r (k + 29) root 0x2022ad := by
    have hn : (pipeWriters (r.state k).cpu.external p - 1 ||| pipeReaders (r.state k).cpu.external p) ≠ 0#32 := by
      rw [rd, wr]; decide
    have := s28.dest; rw [decide_eq_true hn] at this; exact this
  obtain ⟨_, _, _, _, _, ep, _, _⟩ :=
    ofile_put_epilogue o hd29 (live.flow fl29)
      (by rw [s28.regs, s27.other 3 (by decide), hregs27, s25.other 3 (by decide), s24.other 3 (by decide),
            s23.other 3 (by decide), s22.other 3 (by decide), s21.regs, s20.regs, s19.regs, s18.regs, sl.rbx])
      (by rw [s28.regs, s27.other 4 (by decide), hregs27, s25.other 4 (by decide), s24.other 4 (by decide),
            s23.other 4 (by decide), s22.other 4 (by decide), s21.regs, s20.regs, s19.regs, s18.regs, sl.rsp])
      hsp_lo hret.hi hsaved29 hlow
  have before : pipeWriters (r.state (k+26)).cpu.external p = 1 := by
    unfold pipeWriters
    exact (stillMemLoadEq (s24.still.trans s25.still) _ 32 (by rw [pipe8_toNat]; omega)).trans
      ((offPipe24 8 (by decide)).trans wr)
  rw [wr] at hwr27
  exact ⟨fl29.trans (ep.allow fun _ => .inr ∘ Or.inl), s25.dest, before, hwr27, hrd27.trans rd⟩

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

def CloseWrites (sp : Word) (slot : Fin 16) (fd : Fin 32) (idx : Fin 128) (p : Fin 16) (x : Word) :=
  StackPart sp x ∨ FdSlotBytes slot fd x ∨ OfileBytes idx x ∨ WriterBytes p x

theorem closeWriterFlow (o : Ordinary r) (h : Reached r k root 0x202ac0)
    (hsp : reg (stage r k) 4 = sp) (hret : Contains (r.state k).cpu.external sp ret)
    (hspace : Space (r.state k).cpu.external sp 5) (hlow : ret.toNat < 2^32)
    (live : LiveTables (r.state k).cpu.external) {slot : Fin 16} {fd : Fin 32} {idx : Fin 128} {p : Fin 16}
    (hproc : reg (stage r k) 7 = Roles.procAddr slot)
    (hfd : reg (stage r k) 6 = num fd.val)
    (hof : fdOfile (r.state k).cpu.external slot fd = idx.val + 1)
    (hone : ofileRefs (r.state k).cpu.external idx = 1#32)
    (hkind : ofileKind (r.state k).cpu.external idx = 4#32)
    (hp : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 p.val)
    (rd : pipeReaders (r.state k).cpu.external p = 1)
    (wr : pipeWriters (r.state k).cpu.external p = 1) :
    Flow r k (k + 60) (CloseWrites sp slot fd idx p) ∧ WriterDrop r (k+49) root p := by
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
  obtain ⟨put,drop⟩ := putWriterFlow o sc.dest sc.rsp sc.saved.1 hsp23 (by decide)
    (live.flow sc.flow) sc.arg hone23 hkind23 hp23 (hrd23.trans rd) (hwr23.trans wr)
  have resPut := (ofile_put_pipe_w o sc.dest sc.rsp sc.saved.1 hsp23 (by decide)
    (live.flow sc.flow) sc.arg hone23 hkind23 hp23).1
  rw [hrd23, hwr23, rd, wr, show pipeWSteps 1 1 = 34 by decide] at resPut
  let m := k + 23 + 34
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
  obtain ⟨_, _, _, _, _, stEnd⟩ :=
    sys_close_epilogue o resPut.dest (resPut.rsp.trans hsp16_8) hsavedM hlow
  have flPre : Flow r k (k + 23) (CloseWrites sp slot fd idx p) :=
    sc.flow.allow fun _ hx => hx.elim Or.inl (.inr ∘ Or.inl)
  have flPut : Flow r (k + 23) m (CloseWrites sp slot fd idx p) :=
    put.allow fun _ hx => hx.elim (fun hs => .inl ⟨hs.1, Nat.lt_of_lt_of_le hs.2 hsp16_le⟩)
      (fun h => h.elim (.inr ∘ .inr ∘ Or.inl) (.inr ∘ .inr ∘ Or.inr))
  exact ⟨(flPre.trans flPut).trans (.plain stEnd),drop⟩

end Channel
end JobChannel.HTTPS.Agent.Low
