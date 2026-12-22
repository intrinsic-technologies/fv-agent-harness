import Harness.Proofs.DirectAccess
import Harness.Proofs.VmMutate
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

open X86Proofs.CFG X86Proofs.Lift _root_.JobChannel.HTTPS.Agent.Low.Direct

section
variable [b : Bindings] {s : Cpu}

private theorem translateWord (r : Active root s) (h : Enabled root s)
    (l : Address_Translation) (access : Memory_Access_Type) (count : Nat)
    (hnum : l.num_bytes = count) (one : count = 8) (fits : l.linear_address.toNat % 8 = 0)
    (shadow : l.is_shadow_stack_access = false) (cpl : l.translation_cpl = 0)
    {pa : Address} (lo : 2^32 ≤ pa.toNat) (hi : pa.toNat + count ≤ 2^38)
    (addr : l.linear_address = pa + directOffset) :
    ∃ p, (Translate_Linear_To_Physical l access).run s = (.ok p, s) ∧
      IdentityAccess p pa count := by
  obtain ⟨tr,ht,res,_,wb⟩ := translate r h l access shadow cpl lo (by omega) addr
  refine ⟨_,bus_translateLinearToPhysical_run s s l access tr r.cr0
    (isLinearAccessSplitAcross4KBPages_run_of_fits s _ _ r.cr0 (by omega) (by omega)) ht,
    ⟨by show 0 ≤ l.translation_cpl ∧ l.translation_cpl ≤ 3; omega, fun hs => ?_, fun i => ?_,wb⟩⟩
  · cases hs
  · simp only [physicalByteAddress,singleTranslation,Bool.false_and,Bool.false_eq_true,
      ↓reduceIte,res]
    rfl

private theorem logicalWord (r : Active root s) (h : Enabled root s) (seg : Segment) (off va : Address)
    (access : SegAccess seg off va) {n : Nat}
    (hn : n = 64) (fits : va.toNat % 8 = 0)
    {pa : Address} (ok : Span s.external va pa (n/8)) (v : BitVec n) :
    (Logical_Mem_Write (size := n) seg off v .Normal_Alignment false false .Memory_Type_Unknown false).run s =
      (.ok (), {dataAccess s "store" with external := memStore s.external pa v}) := by
  let t : Cpu := {s with oracle := oracleSkip s.oracle 464}
  have rt : Active root t := r.of_fixedPart rfl r.tables
  have ht : Enabled root t := h.keep rfl (fun _ _ => rfl)
  have hl := linear r seg off va access n (by omega) ok
  obtain ⟨p,tr,id⟩ := translateWord rt ht (accessLinear s seg off va n)
    .Memory_Write (n/8) rfl (by omega) fits rfl r.kernel ok.lo ok.hi ok.address
  letI := fetch root
  letI := data root
  have phys := physicalMemWrite_run n (by omega) id v t rt.smrr ok.present
  unfold Logical_Mem_Write
  rw [X86Proofs.accelerated_eq_self]
  unfold Logical_Mem_Write.source
  subst n <;>
  · simp (config := { decide := true }) only [assert_of_true, ↓reduceIte, pure_bind]
    rw [specM_bind_run _ _ (checkWritePermission_run_of_mode _ _
      (in64BitMode_of_flatCode64 r.cpu.cs r.cpu.efer.lma))]
    refine (specM_bind_run _ _ (createLogicalAddress_run s seg off _ (by decide))).trans ?_
    refine (specM_bind_run _ _ (show (get : X86.Runtime.SpecM X86.Exception Cpu Cpu).run t = (.ok t,t) from rfl)).trans ?_
    refine (specM_bind_run _ _ hl).trans ?_
    refine (specM_bind_run _ _ rfl).trans ?_
    refine (specM_bind_run _ _ (checkDataWriteBreakpoint_run t _ _ rt.cpu.debug)).trans ?_
    refine (specM_bind_run _ _ tr).trans ?_
    exact phys

private theorem storeForm {pa : Address} {asz : Int} (s t u : Cpu)
    (ip : BitVec 64)
    (ctx : Instruction_Context)
    (mod : BitVec 2) (rm : BitVec 3) 
    (hsize : ctx.operand_size = 64) (haddr : ctx.address_size = asz)
    (hlock : ctx.lock_prefix_present = false) (off next addr : BitVec 64) (seg : Segment)
    (isRip : Bool) {baseUsesRsp : Bool} (imm : BitVec 32)
    (hea : (Effective_Address asz ctx mod rm 1 ip).run s = (.ok (off, seg, next, isRip, baseUsesRsp), t))
    (hfetch : (Mem_Fetch next 32).run t = (.ok imm, u))
    (hrip : Handle_RIP_Relative_Address asz isRip off (BitVec.add next 4#64) = .ok addr)
    (lin : BitVec 64) (hseg : SegAccess seg addr lin)
    (hu : Active root u) (wide : Enabled root u)
    (hw : Span u.external lin pa 8) (fits : lin.toNat % 8 = 0) :
    (X86.Instructions.MOV_MEMv_IMMz_1 ip ctx mod rm).run s =
      (.ok (), writeResult (dataAccess u "store") (.mem pa : Operand 64)
        (movSpec (imm.signExtend 64)) (BitVec.add next 4#64)) := by
  have hcontext :
        {ctx with operand_size := 64, address_size := asz, lock_prefix_present := false} = ctx := by
      cases ctx
      simp_all
  rw [← hcontext]
  have ok : Active root (withNextIP u (BitVec.add next 4#64)) :=
    hu.of_fixedPart rfl hu.tables
  have hwrite := logicalWord ok (wide.keep rfl (fun _ _ => rfl)) seg addr lin hseg
    rfl fits hw (imm.signExtend 64)
  unfold X86.Instructions.MOV_MEMv_IMMz_1
  have hrip' : ∀ X, X = BitVec.add next 4#64 →
      Handle_RIP_Relative_Address asz isRip off X = .ok addr := fun X hX => hX ▸ hrip
  refine (specM_bind_run _ _ hea).trans ?_
  repeat spec_bind_rfl
  spec_bind_with hfetch
  iterate 3 spec_bind_rfl
  refine (specM_bind_run _ _ (s := u) (value := addr) (by rw [hrip' _ ?_]; rfl; rfl)).trans ?_
  spec_run [Logical_Mem_Write => hwrite]

private theorem wideStep {pa : Address} (s : Cpu) (r : Active root s) (wide : Enabled root s)
    (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) (imm : BitVec 32)
    (hcode : codeBytes root s (rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)))
    (hlow : s.RIP.toNat + (7 + am.tail.length) ≤ 2^32)
    (hw : Span s.external (am.addrAt s (7 + am.tail.length)) pa 8)
    (fits : (am.addrAt s (7 + am.tail.length)).toNat % 8 = 0) :
    X86.Machine.step s = some (.next (X86Proofs.afterStep s (7 + am.tail.length) fun t =>
      writeResult (dataAccess t "store") (.mem pa : Operand 64)
        (movSpec (imm.signExtend 64)) (BitVec.add s.RIP (BitVec.ofNat 64 (7 + am.tail.length))))) := by
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have h : ReadyToStep s := r.toReady
  have htl := am.tail_length_le
  have hlow' : s.RIP.toNat + (rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)).length ≤
      2^32 := by
    simp only [List.length_cons, List.length_append, immBytes_length]; omega
  have hdecode := decodeLegacy0_run_of_pfx_C7_memory s h rex (am.modrm 0) (rexContext s.DS rex.toBitVec) rfl
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (by rw [AddrMode.modrmReg_modrm]) _ hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP
      (rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)) := hcode
  have hea := effectiveAddress_run_data (beforeFetch s) 4 h.fetchReady am hv
    (rexContext s.DS rex.toBitVec) (AddrContext.rex _ _ am hx hb) hc hlow' 3
    (fun j hj => getElem?_cons3_append _ _ _ _ _ j hj) (by simp; omega) (by omega)
  replace hea : (Effective_Address 64 (rexContext s.DS rex.toBitVec) am.mod am.rm 1
      (BitVec.add s.RIP 3#64)).run (afterFetches (beforeFetch s) 4) =
      (.ok (am.offset (beforeFetch s), nullDataSegment (if am.isStack = true then s.SS else s.DS),
        BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)), am.isRip, am.baseUsesRsp),
        afterFetches (beforeFetch s) (4 + am.tail.length)) := hea
  have himm := memFetch_run_of_bytesAt_imm (beforeFetch s) (4 + am.tail.length) h.fetchReady hc hlow' 32
    (by decide) imm (3 + am.tail.length)
    (fun j hj => by
      have := immBytes_getElem?_append (rex :: 0xC7 :: am.modrm 0 :: am.tail) imm j hj
      simp only [List.length_cons, List.cons_append] at this
      rwa [show am.tail.length + 1 + 1 + 1 + j = 3 + am.tail.length + j by omega] at this)
    (by simp; omega) (by omega)
  rw [show 4 + am.tail.length + 32 / 8 = 7 + am.tail.length + 1 by omega] at himm
  let u := afterFetches (beforeFetch s) (7 + am.tail.length + 1)
  have hu : Active root u := r.of_fixedPart rfl r.tables
  have wu : Enabled root u := wide.keep rfl (fun _ _ => rfl)
  have hsegs := DataModel.modelReady_segments h.model am.isStack
  have hmode : In64BitMode u := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hend : BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))) 4#64 =
      BitVec.add s.RIP (BitVec.ofNat 64 (7 + am.tail.length)) := by
    have := add_ofNat_add s.RIP (3 + am.tail.length) 4
    rw [show 3 + am.tail.length + 4 = 7 + am.tail.length by omega] at this
    exact this
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))) 4#64)
  rw [show am.addr (beforeFetch s) _ = am.addrAt s (7 + am.tail.length) by
    rw [hend]; exact AddrMode.addr_of_gpr rfl _] at hrip
  rw [storeForm _ _ u _ _ _ _ (hrex.operand_size s.DS) rfl rfl _ _ _ _ _ imm
    hea himm hrip _ (SegAccess.nullData _ hsegs.1 hsegs.2 _) hu wu hw fits, hend] at hdecode
  apply eq_of_finishDecoded (fun t : Cpu => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_rex_legacy0 s _ h rex 0xC7 _ hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem zeroWordOp {pa : Word} {C : Prop} (h : At root s 0x206f70 C) (map : Enabled root s)
    (addr : reg s 0 + (reg s 1 <<< 3) + 0 = pa + directOffset)
    (ok : Span s.external (pa + directOffset) pa 8) (fits : (pa + directOffset).toNat % 8 = 0) :
    X86.Machine.step s = some (.next (X86Proofs.afterStep s 8 fun t =>
      {withNextIP (dataAccess t "store") (BitVec.add s.RIP 8#64) with
        external := memStore t.external pa (0 : Word)})) := by
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  let am : AddrMode := .sib 0 (some 1) 3 .none
  have encoded : Slice 0x206f70 (0x48 :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 0)) := by
    rw [show 0x48 :: 0xc7 :: am.modrm 0 :: (am.tail ++ immBytes 32 0) = [0x48,0xc7,4,0xc8,0,0,0,0] by decide]; exact bytes206f70
  have seen := (encoded.fetch (s := s) h.code).bytesAt
  rw [←h.pc] at seen
  have ea : am.addrAt s (7 + am.tail.length) = pa + directOffset := addr
  exact wideStep (pa := pa) s h.ready map 0x48 (by decide) am (by decide) rfl rfl 0 seen
    (by rw [h.pc]; decide) (by rw [ea]; exact ok) (by rw [ea]; exact fits)

end
end VmClock
end JobChannel.HTTPS.Agent.Low
