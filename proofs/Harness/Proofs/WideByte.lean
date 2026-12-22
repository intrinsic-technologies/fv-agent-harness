import Harness.Proofs.WideLogical
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

namespace Direct
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

abbrev codeBytes [Bindings] (root : Word) (s : Cpu) (bs : List UInt8) : Prop :=
  letI := fetch root
  BytesAt s s.RIP bs

private theorem movzxForm [Bindings] {pa : Address} (s t : Cpu) (ip : Address)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3)
    (hsize : ctx.operand_size = 32) (haddr : ctx.address_size = 64) (hlock : ctx.lock_prefix_present = false)
    (off next addr : Address) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address 64 ctx mod rm 1 ip).run s = (.ok (off,seg,next,isRip,baseUsesRsp),t))
    (hrip : Handle_RIP_Relative_Address 64 isRip off next = .ok addr)
    (lin : Address) (hs : SegAccess seg addr lin) (r : Active root t) (f : Enabled root t)
    (ok : Span t.external lin pa 1) :
    (X86.Instructions.MOVZX_GPRv_MEMb_1 ip ctx mod reg rm).run s =
      (.ok (), writeResult (dataAccess t "load") (.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 32)
        (movzxSpec 32 (memLoad t.external pa 8)) next) := by
  have hc : {ctx with operand_size := 32, address_size := 64, lock_prefix_present := false} = ctx := by
    cases ctx; simp_all
  rw [← hc]
  have rd := logicalRead (n := 8) r f seg addr lin hs rfl ok
  have mode := in64BitMode_of_flatCode64 r.cpu.cs r.cpu.efer.lma
  unfold X86.Instructions.MOVZX_GPRv_MEMb_1
  simp only [writeResult, Operand.write_reg32]
  refine (specM_bind_run _ _ hea).trans ?_
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [
    Logical_Mem_Read => rd,
    liftM => movzx_operation_of_sizes _ 8 32 (by decide) (by decide) _,
    Write_GPR => writeGPR32_run _ _ _ (mode.of_cs_lma_eq rfl rfl)]

private theorem movStoreForm [Bindings] {pa : Address} (s t : Cpu) (ip : Address)
    (ctx : Instruction_Context) (mod : BitVec 2) (reg rm : BitVec 3)
    (hreg : ctx.rex_prefix_present = true ∨ (gprNumber ctx.rex_r4 ctx.rex_r3 reg).toNat < 4)
    (haddr : ctx.address_size = 64) (hlock : ctx.lock_prefix_present = false)
    (off next addr : Address) (seg : Segment) (isRip : Bool) {baseUsesRsp : Bool}
    (hea : (Effective_Address 64 ctx mod rm 1 ip).run s = (.ok (off,seg,next,isRip,baseUsesRsp),t))
    (hrip : Handle_RIP_Relative_Address 64 isRip off next = .ok addr)
    (lin : Address) (hs : SegAccess seg addr lin) (r : Active root t) (f : Enabled root t)
    (ok : Span t.external lin pa 1) :
    (X86.Instructions.MOV_MEMb_GPR8_1 ip ctx mod reg rm).run s =
      let src := (Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 8).read t
      (.ok (), {withNextIP (dataAccess t "store") next with
        external := memStore t.external pa src}) := by
  have hc : {ctx with address_size := 64, lock_prefix_present := false} = ctx := by cases ctx; simp_all
  rw [← hc]
  have mode := in64BitMode_of_flatCode64 r.cpu.cs r.cpu.efer.lma
  have r' : Active root (withNextIP t next) := r.of_fixedPart rfl r.tables
  have wr := logicalWrite (n := 8) r' (f.keep rfl fun _ _ => rfl) seg addr lin hs rfl ok
    ((Operand.reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg) : Operand 8).read t)
  unfold X86.Instructions.MOV_MEMb_GPR8_1
  refine (specM_bind_run _ _ hea).trans ?_
  repeat spec_bind_rfl
  spec_bind_with (readGPR8_run_of_lowByte _ _ _ (lowByte_of_rex hreg) mode)
  refine (specM_bind_run _ _ (s := t) (value := addr) (by rw [hrip]; rfl)).trans ?_
  spec_run [Logical_Mem_Write => wr]

theorem movzx32_step [Bindings] {pa : Address} {s : Cpu}
    (r : Active root s) (f : Enabled root s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 7)
    (hsize : (scanContext s.DS (PrefixSegments.ofState s) pre).operand_size = 32)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (segments : let seg := if am.isStack then s.SS else s.DS
                seg.is_code.isSome ∧ seg.is_64bit_mode_data_segment.isSome)
    (hcode : codeBytes root s (pre ++ 0x0F :: 0xB6 :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ 2^32)
    (hread : Span s.external (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre)
      (am.addrAt s (pre.length + 3 + am.tail.length))) pa 1) :
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let dst : Operand 32 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
    X86.Machine.step s = some (.next (X86Proofs.afterStep s (pre.length + 3 + am.tail.length) fun t =>
      writeResult (dataAccess t "load") dst
        (movzxSpec 32 (memLoad s.external pa 8))
        (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length))))) := by
  letI := fetch root
  letI : MemoryLayout Uart.Bus := layout
  have h : ReadyToStep s := r.toReady
  have rr (k : Nat) : Active root (afterFetches (beforeFetch s) k) := r.of_fixedPart rfl r.tables
  have ff (k : Nat) : Enabled root (afterFetches (beforeFetch s) k) := f.keep rfl fun _ _ => rfl
  intro ctx dst
  have hlen' : (pre ++ 0x0F :: 0xB6 :: am.modrm reg :: am.tail).length =
      pre.length + 3 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat +
      (pre ++ 0x0F :: 0xB6 :: am.modrm reg :: am.tail).length ≤ memoryLimit Uart.Bus := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 3 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have hdecode := decodeLegacy1_run_of_B6_memory s h _ hrex2 (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) _ (pre.length + 1) (by omega)
    (getElem?_pre_esc_op _ _ _ _) (getElem?_pre_esc_modrm _ _ _ _) hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hcode2 : BytesAt s s.RIP
      ((pre ++ [(0x0F : UInt8)]) ++ 0xB6 :: am.modrm reg :: (am.tail ++ [])) := by
    simpa only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using (show BytesAt s s.RIP _ from hcode)
  have hlow2 : s.RIP.toNat +
      ((pre ++ [(0x0F : UInt8)]) ++ 0xB6 :: am.modrm reg :: (am.tail ++ [])).length ≤ memoryLimit Uart.Bus := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hea := memAlu_ea_seg_data s h (pre ++ [0x0F]) 0xB6 reg am hv [] _ hctx hcode2 hlow2
    (by simp; omega)
  rw [show (pre ++ [(0x0F : UInt8)]).length = pre.length + 1 by simp,
    show pre.length + 1 + 2 + am.tail.length = pre.length + 3 + am.tail.length by omega,
    show pre.length + 1 + 3 + am.tail.length = pre.length + 3 + am.tail.length + 1 by omega] at hea
  rw [movzxForm _ _ _ _ _ _ _ hsize haddr hlock _ _ _ _ _ hea hrip _
    (SegAccess.eff hctx.seg _ segments.1 segments.2 _) (rr _) (ff _) hread]
    at hdecode
  simp -failIfUnchanged only [afterFetches_external, beforeFetch_external] at hdecode
  apply eq_of_finishDecoded (fun t : Cpu => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy1 s _ h pre 0xB6 _ hpre ⟨by decide, by decide⟩ (by omega) hcode hlow'
    hdecode ((hmode (pre.length + 3 + am.tail.length + 1)).of_cs_lma_eq rfl rfl)

theorem mov8_step [Bindings] {pa : Address} {s : Cpu}
    (r : Active root s) (f : Enabled root s) (pre : List UInt8)
    (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 8)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am)
    (hreg : (scanContext s.DS (PrefixSegments.ofState s) pre).rex_prefix_present = true ∨
      (gprNumber (scanContext s.DS (PrefixSegments.ofState s) pre).rex_r4 (scanContext s.DS (PrefixSegments.ofState s) pre).rex_r3
        reg).toNat < 4)
    (segments : let seg := if am.isStack then s.SS else s.DS
                seg.is_code.isSome ∧ seg.is_64bit_mode_data_segment.isSome)
    (hcode : codeBytes root s (pre ++ 0x88 :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (pre.length + 2 + am.tail.length) ≤ 2^32)
    (hw : Span s.external (segAddr (scanContext s.DS (PrefixSegments.ofState s) pre) (am.addrAt s (pre.length + 2 + am.tail.length))) pa 1) :
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let src : Operand 8 := .reg (gprNumber ctx.rex_r4 ctx.rex_r3 reg)
    X86.Machine.step s = some (.next (X86Proofs.afterStep s (pre.length + 2 + am.tail.length) fun t =>
      {withNextIP (dataAccess t "store") (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length))) with
        external := memStore t.external pa (src.read s)})) := by
  letI := fetch root
  letI : MemoryLayout Uart.Bus := layout
  have h : ReadyToStep s := r.toReady
  have rr (k : Nat) : Active root (afterFetches (beforeFetch s) k) := r.of_fixedPart rfl r.tables
  have ff (k : Nat) : Enabled root (afterFetches (beforeFetch s) k) := f.keep rfl fun _ _ => rfl
  intro ctx src
  have hlen' : (pre ++ 0x88 :: am.modrm reg :: am.tail).length =
      pre.length + 2 + am.tail.length := by simp; omega
  have hlow' : s.RIP.toNat +
      (pre ++ 0x88 :: am.modrm reg :: am.tail).length ≤ memoryLimit Uart.Bus := by
    rw [hlen']; exact hlow
  have h5 := am.tail_length_le
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (pre.length + 2 + am.tail.length)))
  rw [AddrMode.addr_of_gpr rfl] at hrip
  have hdecode := decodeLegacy0_run_of_88_memory s h _ hrex2 (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) _ pre.length (by omega)
    (getElem?_pre_op _ _ _ _) (getElem?_pre_modrm _ _ _ _) hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hcode2 : BytesAt s s.RIP
      (pre ++ 0x88 :: am.modrm reg :: (am.tail ++ [])) := by
    simpa only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using (show BytesAt s s.RIP _ from hcode)
  have hlow2 : s.RIP.toNat +
      (pre ++ 0x88 :: am.modrm reg :: (am.tail ++ [])).length ≤ memoryLimit Uart.Bus := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hea := memAlu_ea_seg_data s h pre 0x88 reg am hv [] _ hctx hcode2 hlow2 (by omega)
  rw [show pre.length + 3 + am.tail.length = pre.length + 2 + am.tail.length + 1 by omega] at hea
  rw [movStoreForm _ _ _ _ _ _ _ hreg haddr hlock _ _ _ _ _ hea hrip
    _ (SegAccess.eff hctx.seg _ segments.1 segments.2 _) (rr _) (ff _) hw] at hdecode
  simp -failIfUnchanged only [Operand.read_afterFetches, Operand.read_beforeFetch, afterFetches_external, beforeFetch_external] at hdecode
  apply eq_of_finishDecoded (fun t : Cpu => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_scan_legacy0 s _ h pre 0x88 _ hpre
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by omega) hcode hlow' hdecode
    ((hmode (pre.length + 2 + am.tail.length + 1)).of_cs_lma_eq rfl rfl)

end Direct
end JobChannel.HTTPS.Agent.Low
