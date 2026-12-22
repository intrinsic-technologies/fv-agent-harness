import Harness.Proofs.TrapOps
import X86Proofs.Step.Canonical
import X86Proofs.Step.Decode.Legacy1Opcode05

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore false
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

open X86Proofs.VM Loop
namespace Trap
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
variable {l u : Nat} {mem mem' : Ram} {sp ret w : Word}

private theorem extractLsb'_setSlice_of_disjoint (x : BitVec 64) (lo w lo' w' : Nat) (v : BitVec w)
    (h : lo + w ≤ lo' ∨ lo' + w' ≤ lo) :
    (X86.Runtime.setSlice x lo w v).extractLsb' lo' w' = x.extractLsb' lo' w' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases hk : lo' + i < 64
  · rw [getLsbD_setSlice _ _ _ _ _ hk]
    split
    · omega
    · rfl
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]

private theorem extractLsb'_setSlice_self (x : BitVec 64) (lo w : Nat) (v : BitVec w)
    (h : lo + w ≤ 64) : (X86.Runtime.setSlice x lo w v).extractLsb' lo w = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [getLsbD_setSlice _ _ _ _ _ (by omega)]
  simp only [Nat.le_add_right, true_and, Nat.add_lt_add_iff_left, hi, ↓reduceIte,
    Nat.add_sub_cancel_left]

theorem readSlice_writeSlice_of_disjoint {ε : Type} {m : Type → Type} [Monad m]
    [MonadExcept (X86.Runtime.Error ε) m] (d : X86.Runtime.InitializedBits 64) (lo w lo' w' : Int) (v : X86.Runtime.Bits w)
    (h0 : 0 ≤ lo ∧ 0 ≤ w ∧ 0 ≤ lo' ∧ 0 ≤ w') (h : lo + w ≤ lo' ∨ lo' + w' ≤ lo) :
    ((d.writeSlice lo w v).readSlice lo' w' : m (X86.Runtime.Bits w')) = d.readSlice lo' w' := by
  cases d
  simp only [X86.Runtime.InitializedBits.writeSlice, X86.Runtime.InitializedBits.readSlice,
    X86.Runtime.BitSlice.get, X86.Runtime.assignSlice]
  have h' : lo.toNat + w.toNat ≤ lo'.toNat ∨ lo'.toNat + w'.toNat ≤ lo.toNat := by omega
  simp only [extractLsb'_setSlice_of_disjoint _ _ _ _ _ _ h']

theorem readSlice_writeSlice_self {ε : Type} {m : Type → Type} [Monad m]
    [MonadExcept (X86.Runtime.Error ε) m] (d : X86.Runtime.InitializedBits 64) (lo w : Int) (v : X86.Runtime.Bits w)
    (h0 : 0 ≤ lo ∧ 0 ≤ w) (h : lo + w ≤ 64) :
    ((d.writeSlice lo w v).readSlice lo w : m (X86.Runtime.Bits w)) = pure v := by
  cases d
  simp only [X86.Runtime.InitializedBits.writeSlice, X86.Runtime.InitializedBits.readSlice,
    X86.Runtime.BitSlice.get, X86.Runtime.assignSlice]
  have h' : lo.toNat + w.toNat ≤ 64 := by omega
  simp only [extractLsb'_setSlice_self _ _ _ _ h', beq_self_eq_true, ↓reduceIte]

theorem flatCode64_of_reads (seg : Segment)
    (hS : ∀ {ε : Type} {m : Type → Type} [Monad m] [MonadExcept (X86.Runtime.Error ε) m],
      (seg.descriptor.readSlice 44 1 : m (X86.Runtime.Bits 1)) = pure 1#1)
    (hC : ∀ {ε : Type} {m : Type → Type} [Monad m] [MonadExcept (X86.Runtime.Error ε) m],
      (seg.descriptor.readSlice 43 1 : m (X86.Runtime.Bits 1)) = pure 1#1)
    (hL : ∀ {ε : Type} {m : Type → Type} [Monad m] [MonadExcept (X86.Runtime.Error ε) m],
      (seg.descriptor.readSlice 53 1 : m (X86.Runtime.Bits 1)) = pure 1#1)
    (hD : ∀ {ε : Type} {m : Type → Type} [Monad m] [MonadExcept (X86.Runtime.Error ε) m],
      (seg.descriptor.readSlice 54 1 : m (X86.Runtime.Bits 1)) = pure 0#1)
    (hvalid : seg.descriptor_valid = some true)
    (hdata : seg.is_64bit_mode_data_segment = some false ∨
      (seg.is_64bit_mode_data_segment = some true ∧ Get_Segment_Base seg = Except.ok 0#64)) :
    FlatCode64 seg := by
  have hisCode : Is_Code_Segment seg = Except.ok true := by
    unfold Is_Code_Segment
    simp only [Segment_Descriptor.S.partial, Segment_Descriptor.Code.partial, hS, hC]
    rfl
  have hL' : ∀ {σ : Type} (s : X86.State σ),
      (Segment_Descriptor.L.partial seg.descriptor :
        X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 1)).run s = (.ok 1#1, s) :=
    fun s => by simp only [Segment_Descriptor.L.partial, hL]; rfl
  have hD' : ∀ {σ : Type} (s : X86.State σ),
      (Segment_Descriptor.D.partial seg.descriptor :
        X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 1)).run s = (.ok 0#1, s) :=
    fun s => by simp only [Segment_Descriptor.D.partial, hD]; rfl
  have his64 : ∀ {σ : Type} (s : X86.State σ), s.IA32_EFER.LMA = 1 →
      (Is_64Bit_Code_Segment seg).run s = (.ok true, s) := by
    intro σ s hlma
    unfold Is_64Bit_Code_Segment
    rw [accelerated_eq_self]
    unfold Is_64Bit_Code_Segment.source
    spec_run [Is_Code_Segment => hisCode, Segment_Descriptor.L.partial => hL' s,
      Segment_Descriptor.D.partial => hD' s]
    simp [hlma, HAnd.hAnd, AndOp.and, strictAnd]
  refine ⟨his64, ?_⟩
  intro σ s offset hlma
  have hsys : Is_System_Segment seg = Except.ok false := by
    unfold Is_System_Segment
    simp only [Segment_Descriptor.S.partial, hS, hvalid]
    rfl
  unfold Compute_Linear_Address
  rcases hdata with hd0 | ⟨hd1, hbase⟩
  · rw [specM_bind_run _ _ (his64 s hlma)]
    simp [hsys, hd0, X86.Runtime.readInitialized, x86_runtime, bind, pure,
      Except.mapError, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
      liftM, ExceptT.mk, ExceptT.run, ExceptT.pure, ExceptT.bind, ExceptT.bindCont,
      StateT.bind, StateT.pure, HOr.hOr, OrOp.or, strictOr]
  · rw [specM_bind_run _ _ (his64 s hlma)]
    simp [hsys, hd1, hbase, X86.Runtime.readInitialized, x86_runtime, bind, pure,
      Except.mapError, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
      liftM, ExceptT.mk, ExceptT.run, ExceptT.pure, ExceptT.bind, ExceptT.bindCont,
      StateT.bind, StateT.pure, HOr.hOr, OrOp.or, strictOr, BitVec.zero_add]

theorem data_isSome_of_flatCode64 {σ : Type} (s : X86.State σ) (hlma : s.IA32_EFER.LMA = 1)
    {cs : Segment} (hcs : FlatCode64 cs) : cs.is_64bit_mode_data_segment.isSome := by
  have hl := hcs.linear s 0 hlma
  unfold Compute_Linear_Address at hl
  rw [specM_bind_run _ _ (hcs.is64Bit s hlma)] at hl
  cases hd : cs.is_64bit_mode_data_segment
  · exfalso
    cases hsys : Is_System_Segment cs <;>
    simp [hsys, hd, X86.Runtime.readInitialized, x86_runtime, bind, pure,
      Except.mapError, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
      liftM, ExceptT.mk, ExceptT.run, ExceptT.pure, ExceptT.bind, ExceptT.bindCont,
      StateT.bind, StateT.pure, HOr.hOr, OrOp.or, strictOr, throw, throwThe,
      MonadExceptOf.throw] at hl <;>
    exact absurd (congrArg Prod.fst hl) (by intro e; cases e)
  · rfl

private theorem decodeLegacy1_run_of_opcode07 [Bindings] {σ : Type} [PhysicalMemory σ]
    [Translate_Linear_To_Physical.Semantics σ]
    (s u : X86.State σ) (ip : BitVec 64) (context : Instruction_Context)
    (hrex2 : context.rex2_prefix_present = false) (hmode : In64BitMode u)
    (hfetch : (Mem_Fetch ip 8).run s = (.ok 0x07#8, u)) :
    (Decode_Legacy_1 ip context).run s = some ((Decode_Legacy_1_Opcode_07 ip context).run u) := by
  unfold Decode_Legacy_1
  rw [ite_eq_right (fun h => Bool.false_ne_true (hrex2.symm.trans h))]
  rw [partialSpecM_liftTotal_bind_run _ _ hfetch]
  rw [partialSpecM_liftTotal_bind_run _ _ hmode]
  rfl

private theorem decodeLegacy1Opcode07_run_of_sysret64 [Bindings] {σ : Type}
    (s : X86.State σ) (ip : BitVec 64) (context : Instruction_Context)
    (hrexw : context.rex_w = 1#1) (hmode : In64BitMode s) :
    (Decode_Legacy_1_Opcode_07 ip context).run s =
      (X86.Instructions.SYSRET64 (BitVec.add ip 1#64) context).run s := by
  unfold Decode_Legacy_1_Opcode_07
  rw [specM_bind_run _ _ hmode]
  have hz : (Std.Bits.Zero 8 : X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 8)).run s =
      (.ok 0#8, s) := rfl
  rw [specM_bind_run _ _ hz]
  have hsel : Select_Legacy_1_Opcode_07 context true 0#8 = Except.ok 2 := by
    simp [Select_Legacy_1_Opcode_07, hrexw, x86_runtime, pure, Except.pure,
      HAnd.hAnd, AndOp.and, strictAnd]
  refine (specM_bind_run _ _ (s := s) (t := s) (value := 2) (by rw [hsel]; rfl)).trans ?_
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  exact specM_bind_pure_unit_run _ s

theorem cetIsShadowStackEnabled_run_of_cr4 {σ : Type} (s : X86.State σ) (cpl : Int)
    (hcpl : 0 ≤ cpl ∧ cpl ≤ 3) (hcet : s.CR4.CET = 0) :
    (CET.Is_Shadow_Stack_Enabled cpl).run s = (.ok false, s) := by
  have hbit : (X86.CR4.CET : X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 1)).run s =
      (.ok 0#1, s) := by
    change (Except.ok (BitVec.extractLsb' 23 1 s.CR4), s) = _
    rw [show BitVec.extractLsb' 23 1 s.CR4 = 0#1 from hcet]
  have hrange : X86.Runtime.inRange cpl 0 3 = true := by
    simp [X86.Runtime.inRange, hcpl.1, hcpl.2]
  have hassert : (X86.Runtime.assert (X86.Runtime.inRange cpl 0 3) :
      X86.Runtime.SpecM X86.Exception (X86.State σ) Unit).run s = (.ok (), s) := by
    rw [assert_of_true hrange]; rfl
  unfold CET.Is_Shadow_Stack_Enabled
  spec_run [X86.Runtime.assert => hassert, X86.CR4.CET => hbit]

theorem isEndBranchEnabled_run_of_cr4 {σ : Type} (s : X86.State σ) (cpl : Int)
    (hcpl : 0 ≤ cpl ∧ cpl ≤ 3) (hcet : s.CR4.CET = 0) :
    (Is_End_Branch_Enabled cpl).run s = (.ok false, s) := by
  have hbit : (X86.CR4.CET : X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 1)).run s =
      (.ok 0#1, s) := by
    change (Except.ok (BitVec.extractLsb' 23 1 s.CR4), s) = _
    rw [show BitVec.extractLsb' 23 1 s.CR4 = 0#1 from hcet]
  have hrange : X86.Runtime.inRange cpl 0 3 = true := by
    simp [X86.Runtime.inRange, hcpl.1, hcpl.2]
  have hassert : (X86.Runtime.assert (X86.Runtime.inRange cpl 0 3) :
      X86.Runtime.SpecM X86.Exception (X86.State σ) Unit).run s = (.ok (), s) := by
    rw [assert_of_true hrange]; rfl
  unfold Is_End_Branch_Enabled
  spec_run [X86.Runtime.assert => hassert, X86.CR4.CET => hbit]

theorem currentMode_run_ia32e {σ : Type} (s : X86.State σ)
    (hpe : s.CR0.extractLsb' 0 1 = 1#1) (hlma : s.IA32_EFER.LMA = 1#1) :
    Current_Mode.run s = (.ok .IA32e_Mode, s) := by
  unfold Current_Mode
  rw [specM_bind_run _ _ (by rw [cr0PE_run, hpe] :
    (X86.CR0.PE : X86.Runtime.SpecM X86.Exception (X86.State σ) (BitVec 1)).run s = (.ok 1#1, s))]
  simp only [BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  rw [specM_bind_run (get : X86.Runtime.SpecM X86.Exception (X86.State σ) (X86.State σ)) _ rfl]
  simp [hlma]

theorem branchFar_run_ia32e {σ : Type} (s : X86.State σ) (new_cs : Segment) (new_rip : BitVec 64)
    (hpe : s.CR0.extractLsb' 0 1 = 1#1) (hlma : s.IA32_EFER.LMA = 1#1) :
    (Branch_Far new_cs new_rip).run s =
      (.ok (), { s with
        CS := new_cs
        RIP := new_rip
        Branch_Taken := true
        CPL := (BitVec.extractLsb' 0 2 new_cs.selector).toNat }) := by
  unfold Branch_Far
  spec_run [Current_Mode => currentMode_run_ia32e _ hpe hlma]

theorem sysretq_bus_step [Bindings] [model : MemoryModel Uart.Bus] (s : Cpu)
    (h : ReadyToStep s) (hcpl : s.CPL = 0) (hw : SysretHW s)
    (low : s.GPR[1].toNat < 2^47)
    (hcode : BytesAt s s.RIP [0x48, 0x0f, 0x07]) (hlow : s.RIP.toNat + 3 ≤ model.limit) :
    ∃ t : Cpu, Machine.step s = some (.next t) ∧ t.CPL = 3 ∧ t.RIP = s.GPR[1] ∧
      t.GPR = s.GPR ∧ t.CR3 = s.CR3 ∧
      t.RFLAGS = BitVec.or (BitVec.and s.GPR[11] 0x00000000003C7FD7#64) 2#64 ∧
      t.CS.selector = BitVec.or (BitVec.add (X86.Runtime.sliceInclusive s.IA32_STAR 63 48) 16#16) 3#16 ∧
      t.SS.selector = BitVec.or (BitVec.add (X86.Runtime.sliceInclusive s.IA32_STAR 63 48) 8#16) 3#16 ∧
      t.external = s.external ∧ FlatCode64 t.CS ∧ TrapKept s t := by
  have hrex48 : RexPrefix (0x48 : UInt8).toBitVec := by simp [RexPrefix]
  have hfe := fetchAndExecute_scan_legacy1 s h [0x48] 0x07 []
    (by simp [hrex48.scanPrefix]) (by decide) (by decide) hcode hlow
  simp only [List.length_cons, List.length_nil, Nat.zero_add,
    scanContext_rex s.DS (PrefixSegments.ofState s) hrex48] at hfe
  let u3 := afterFetches (beforeFetch s) 3
  let u4 := afterFetches (beforeFetch s) 4
  have hfop := memFetch_run_of_bytesAt (beforeFetch s) 3 h.fetchReady
    (bytes := [0x48, 0x0F, 0x07]) (by exact hcode) hlow 2 (by decide) (by decide)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hfop
  have hmode4 : In64BitMode u4 := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hdisp := decodeLegacy1_run_of_opcode07 u3 u4 (BitVec.add s.RIP 2#64)
    (rexContext s.DS (0x48 : UInt8).toBitVec) rfl hmode4 hfop
  have hdec07 := decodeLegacy1Opcode07_run_of_sysret64 u4 (BitVec.add s.RIP 2#64)
    (rexContext s.DS (0x48 : UInt8).toBitVec) rfl hmode4
  have hcan48 : Is_Canonical_Wrt_Position s.GPR[1] 48 = Except.ok true := by
    change (if (s.GPR[1].extractLsb' 47 1 == 0#1) then
        Except.ok (s.GPR[1].extractLsb' 48 16 == 0#16)
      else Except.ok (s.GPR[1].extractLsb' 48 16 == BitVec.allOnes 16)) = _
    have b47 : s.GPR[1].extractLsb' 47 1 = 0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      change s.GPR[1].toNat / 2^47 % 2 = 0; omega
    have b48 : s.GPR[1].extractLsb' 48 16 = 0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      change s.GPR[1].toNat / 2^48 % 2^16 = 0; omega
    rw [b47, b48]; rfl
  have hpe : s.CR0.extractLsb' 0 1 = 1#1 := (MemoryModel.fetchReady_cr0 h.fetchReady).pe
  have hlma : s.IA32_EFER.LMA = 1#1 := h.cpu.efer.lma
  have hla57 : ∀ st : Cpu, st.CR4 = s.CR4 →
      (X86.CR4.LA57 : X86.Runtime.SpecM X86.Exception Cpu (BitVec 1)).run st = (.ok 0#1, st) := by
    intro st hst; change (Except.ok (BitVec.extractLsb' 12 1 st.CR4), st) = (.ok 0#1, st)
    rw [hst, hw.la57]
  have h3rpl_bv : BitVec.extractLsb' 0 2
      (BitVec.or (BitVec.add (X86.Runtime.sliceInclusive s.IA32_STAR 63 48) 16#16) 3#16) = 3#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Nat.zero_add, Bool.true_and]
    let x : BitVec 16 := BitVec.add (X86.Runtime.sliceInclusive s.IA32_STAR 63 48) 16#16
    change (x ||| 3#16).getLsbD i = (3#2).getLsbD i
    simp only [BitVec.getLsbD_or]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  have h3rpl : (BitVec.extractLsb' 0 2
      (BitVec.or (BitVec.add (X86.Runtime.sliceInclusive s.IA32_STAR 63 48) 16#16) 3#16)).toNat = 3 := by
    rw [h3rpl_bv]; rfl
  have hrcx_read : ∀ st : Cpu, st.GPR = s.GPR →
      (X86.Helpers.RCX : X86.Runtime.SpecM X86.Exception Cpu (BitVec 64)).run st =
      (.ok s.GPR[1], st) := fun st hst => by
    change (Except.ok st.GPR[1], st) = (.ok s.GPR[1], st); rw [hst]
  have hsysret_eval : ∃ t : Cpu,
      (X86.Instructions.SYSRET64 (BitVec.add (BitVec.add s.RIP 2#64) 1#64)
        (rexContext s.DS (0x48 : UInt8).toBitVec)).run u4 = (.ok (), t) ∧
      t.Branch_Taken = true ∧ t.CPL = 3 ∧ t.RIP = s.GPR[1] ∧ t.GPR = s.GPR ∧ t.CR3 = s.CR3 ∧
      t.RFLAGS = BitVec.or (BitVec.and s.GPR[11] 0x00000000003C7FD7#64) 2#64 ∧
      t.CS.selector = BitVec.or (BitVec.add (X86.Runtime.sliceInclusive s.IA32_STAR 63 48) 16#16) 3#16 ∧
      t.SS.selector = BitVec.or (BitVec.add (X86.Runtime.sliceInclusive s.IA32_STAR 63 48) 8#16) 3#16 ∧
      t.external = s.external ∧ FlatCode64 t.CS ∧ TrapKept s (finishStep (finishDecoded false t)) := by
    apply Exists.intro
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold X86.Instructions.SYSRET64
      spec_bind_rfl
      let uNext : Cpu := { u4 with Next_IP := BitVec.add (BitVec.add s.RIP 2#64) 1#64 }
      change (X86.Instructions.Operations.SYSRET 64).run uNext = _
      unfold X86.Instructions.Operations.SYSRET
      have hcet_ret : ∀ st : Cpu, st.CR4 = s.CR4 →
          (CET.Is_Shadow_Stack_Enabled
            ((BitVec.extractLsb' 0 2
              (BitVec.or (BitVec.add (X86.Runtime.sliceInclusive s.IA32_STAR 63 48) 16#16) 3#16)).toNat : Int)).run st =
          (.ok false, st) := fun st hst =>
        cetIsShadowStackEnabled_run_of_cr4 st _ (by rw [h3rpl]; decide) (hst ▸ hw.cet)
      spec_bind_rfl
      spec_run_until [In_64Bit_Mode => hmode4.of_cs_lma_eq rfl rfl]
      rw [show (uNext.IA32_EFER.SCE == 0) = false by
        change (s.IA32_EFER.SCE == 0) = false; rw [hw.sce]; rfl]
      simp only [HOr.hOr, OrOp.or, strictOr, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte]
      spec_bind_rfl
      rw [show (uNext.CPL != 0) = false by
        change (s.CPL != 0) = false; rw [hcpl]; rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcan_check : (do
          if ((64 : Int) == 64) = true then do
            let x ← X86.Helpers.RCX
            let l ← X86.CR4.LA57
            let c ← liftM (Is_Canonical_Wrt_Position x (if (l == 1) = true then 57 else 48))
            pure (!c)
          else pure false : X86.Runtime.SpecM X86.Exception Cpu Bool).run uNext = (.ok false, uNext) := by
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [specM_bind_run _ _ (hrcx_read uNext rfl)]
        rw [specM_bind_run _ _ (hla57 uNext rfl)]
        simp only [BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        rw [specM_bind_run _ _ (show (liftM (Is_Canonical_Wrt_Position s.GPR[1] 48) :
            X86.Runtime.SpecM X86.Exception Cpu Bool).run uNext = (.ok true, uNext) by
          rw [hcan48]; rfl)]
        rfl
      rw [specM_bind_run _ _ hcan_check]
      simp only [Bool.false_eq_true, ↓reduceIte]
      spec_run [X86.Helpers.RCX => hrcx_read _ rfl,
        Set_Segment_Base => rfl,
        Segment_Descriptor.setLimit.partial => rfl, Segment_Descriptor.setA.partial => rfl,
        Segment_Descriptor.setR.partial => rfl, Segment_Descriptor.setConforming.partial => rfl,
        Segment_Descriptor.setCode.partial => rfl, Segment_Descriptor.setS.partial => rfl,
        Segment_Descriptor.setDPL.partial => rfl, Segment_Descriptor.setP.partial => rfl,
        Segment_Descriptor.setL.partial => rfl, Segment_Descriptor.setD.partial => rfl,
        Segment_Descriptor.setG.partial => rfl,
        Branch_Far => branchFar_run_ia32e _ _ _ hpe hlma,
        CET.Is_Shadow_Stack_Enabled => hcet_ret _ rfl]
    · rfl
    · exact congrArg Int.ofNat h3rpl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · dsimp only
      refine flatCode64_of_reads _ ?_ ?_ ?_ ?_ rfl ?_
      all_goals try intro ε m _ _
      all_goals try simp (disch := first | decide | omega) only [readSlice_writeSlice_self,
        readSlice_writeSlice_of_disjoint]
      any_goals rfl
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (data_isSome_of_flatCode64 s hlma h.cpu.cs)
      have hb' : u4.CS.is_64bit_mode_data_segment = some b := hb
      rw [hb']
      cases b with
      | false => exact .inl rfl
      | true =>
        refine .inr ⟨rfl, ?_⟩
        unfold Get_Segment_Base
        simp (disch := first | decide | omega) only [Segment_Descriptor.Base.partial,
          Descriptor_High.Base_High.partial, readSlice_writeSlice_self,
          readSlice_writeSlice_of_disjoint]
        rfl
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h.ready.repeatClear.symm, rfl⟩
  obtain ⟨t, heval, hbr, hcpl3, hrip, hgpr, hcr3, hrfl, hcs, hss, hext, hflat, hkept⟩ := hsysret_eval
  rw [hdec07, heval] at hdisp
  have hexec : Fetch_And_Execute.run (beforeFetch s) = some (.ok (), finishDecoded false t) := by
    rw [hfe]; exact completeDecoded_run_ok false _ hdisp
  exact ⟨finishStep (finishDecoded false t), step_of_fetchAndExecute_branch s _ h.readyToStepCore hexec hbr,
    hcpl3, by simpa [finishStep, finishDecoded, hbr] using hrip, hgpr, hcr3, hrfl, hcs, hss, hext, hflat, hkept⟩

theorem sysretqStep (o : Ordinary r) (h : Reached r k root 0x207159)
    (hw : SysretHW (stage r k)) (low : (reg (stage r k) 1).toNat < 2^47)
    (part : Slice 0x207159 [0x48, 0x0f, 0x07]) :
    UserLanded r k (k+1) root NoMask ∧
    (stage r (k+1)).RIP = reg (stage r k) 1 ∧
    (∀ j : BitVec 5, reg (stage r (k+1)) j = reg (stage r k) j) ∧
    (stage r (k+1)).RFLAGS = BitVec.or (BitVec.and (reg (stage r k) 11) 0x00000000003C7FD7#64) 2#64 ∧
    (stage r (k+1)).CS.selector = BitVec.or (BitVec.add (X86.Runtime.sliceInclusive (stage r k).IA32_STAR 63 48) 16#16) 3#16 ∧
    (stage r (k+1)).SS.selector = BitVec.or (BitVec.add (X86.Runtime.sliceInclusive (stage r k).IA32_STAR 63 48) 8#16) 3#16 ∧
    TrapKept (stage r k) (stage r (k+1)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have hcode := (part.fetch h.code).bytesAt
  rw [← h.pc] at hcode
  obtain ⟨t, step, hcpl3, hrip, hgpr, hcr3, hrfl, hcs, hss, hext, hflat, hkept⟩ :=
    sysretq_bus_step (stage r k) h.ready.toReady h.ready.kernel hw low hcode
      (by rw [h.pc]; change (0x207159 : Word).toNat + 3 ≤ 2 ^ 32; decide)
  obtain ⟨res, quiet, frameEq, liveEq⟩ := silentMachineStep o h.covered step hext
  have hnext := res.next o
  refine ⟨⟨Nat.le_succ _, fun j lo hi => by rw [show j = k by omega]; exact quiet,
    fun j lo hi x xlo _ => by rw [show j = k by omega]; exact frameEq x (.inl (by omega)),
    fun x hx _ => frameEq x hx, liveEq,
    by rw [hnext]; exact hcpl3,
    by rw [hnext]; exact hcr3.trans h.ready.cr3eq,
    by rw [hnext, hrip]; exact low,
    by rw [hnext]; exact hflat, advanceCoverage res h.covered⟩,
    by rw [hnext]; exact hrip,
    fun j => by change (stage r (k+1)).GPR[j.toNat] = (stage r k).GPR[j.toNat]; rw [hnext, hgpr],
    by rw [hnext]; exact hrfl,
    by rw [hnext]; exact hcs,
    by rw [hnext]; exact hss,
    by rw [hnext]; exact hkept.withExternal _⟩

def SyscallSegs (t : Cpu) : Prop :=
  t.CS.is_code.isSome ∧ t.CS.is_64bit_mode_data_segment.isSome ∧
  t.SS.is_stack = some true ∧ t.SS.is_code.isSome ∧ t.SS.is_64bit_mode_data_segment.isSome

theorem syscall_bus_step [Bindings] [m : MemoryModel Uart.Bus]
    (s : Cpu) (h : ReadyToStep s) (hcpl : s.CPL = 3) (hsce : s.IA32_EFER.SCE = 1#1)
    (fred : s.CR4.FRED = 0) (cet : s.CR4.CET = 0) (pe : s.CR0.PE = 1)
    (pg : s.CR0.PG = 1) (pae : s.CR4.PAE = 1) (la57 : s.CR4.LA57 = 0)
    (lam : Prelude.ReportsCPUFeature Bindings.processor s CPUID_LAM_Encoding false)
    (canonical : Is_Canonical_Wrt_Position s.IA32_LSTAR 48 = .ok true)
    (code : BytesAt s s.RIP [0x0f, 0x05]) (limit : s.RIP.toNat + 2 ≤ m.limit) :
    ∃ t : Cpu, Machine.step s = some (.next t) ∧ t.CPL = 0 ∧ t.RIP = s.IA32_LSTAR ∧
      t.GPR = Vector.set (Vector.set s.GPR 1 (BitVec.add s.RIP 2#64)) 11 s.RFLAGS ∧
      t.RFLAGS = BitVec.or (BitVec.and s.RFLAGS (BitVec.not s.IA32_FMASK)) 2#64 ∧
      t.CS.selector = Segment_Selector.setRPL (Runtime.sliceInclusive s.IA32_STAR 47 32) 0 ∧
      t.SS.selector = BitVec.add (Runtime.sliceInclusive s.IA32_STAR 47 32) 8#16 ∧
      t.external = s.external ∧ t.traceEventsRev = s.traceEventsRev ∧ t.CR3 = s.CR3 ∧
      FlatCode64 t.CS ∧ SyscallSegs t ∧ TrapKept s t := by
  have hfe := fetchAndExecute_scan_legacy1 s h [] 0x05 [] (by simp) (by decide) (by decide) code limit
  simp only [List.length_nil, Nat.zero_add, scanContext_nil] at hfe
  let u2 := afterFetches (beforeFetch s) 2
  let u3 := afterFetches (beforeFetch s) 3
  have hfop := memFetch_run_of_bytesAt (beforeFetch s) 2 h.fetchReady
    (bytes := [0x0F, 0x05]) code limit 1 (by decide) (by decide)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hfop
  have hmode3 : In64BitMode u3 := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hfeat3 : DecoderFeatures u3 :=
    DecoderFeatures.of_sameControls (s := s) (t := u3) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      h.features
  have hdisp := decodeLegacy1_run_of_opcode05 u2 u3 (BitVec.add s.RIP 1#64) (legacyContext s.DS)
    rfl hmode3 hfop
  have hdec05 := decodeLegacy1Opcode05_run_of_syscall u3 (BitVec.add s.RIP 1#64) (legacyContext s.DS)
    hmode3 hfeat3
  have hadd2 : BitVec.add (BitVec.add s.RIP 1#64) 1#64 = BitVec.add s.RIP 2#64 := BitVec.add_assoc s.RIP 1#64 1#64
  have hdata64 : (Data_Size_Of_Current_Mode (σ := Uart.Bus)).run u3 = (.ok 64, u3) := by
    unfold Data_Size_Of_Current_Mode
    spec_run [Is_64Bit_Code_Segment => h.cpu.cs.is64Bit u3 h.cpu.efer.lma]
  have hfred : ∀ (st : Cpu), st.CR4 = s.CR4 →
      (X86.CR4.FRED (σ := Uart.Bus)).run st = (.ok 0#1, st) := fun st hcr4 => by
    change (Except.ok (BitVec.extractLsb' 32 1 st.CR4), st) = _
    rw [hcr4, show BitVec.extractLsb' 32 1 s.CR4 = 0#1 from fred]
  let uNext : Cpu := { u3 with Next_IP := BitVec.add s.RIP 2#64 }
  have hcan : (Is_Canonical_Wrt_Paging_Mode s.IA32_LSTAR 0 true).run uNext = (.ok true, uNext) := by
    have hlam : Prelude.ReportsCPUFeature Bindings.processor uNext CPUID_LAM_Encoding false :=
      reportsCPUFeature_of_sameControls (s := s) (t := uNext)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ lam
    exact isCanonicalWrtPagingMode_run_zero uNext s.IA32_LSTAR
      pg pae la57 h.cpu.efer.lme (cpuidLAM_run_any uNext hlam) canonical true
  have hpe : s.CR0.extractLsb' 0 1 = 1#1 := pe
  have hlma : s.IA32_EFER.LMA = 1#1 := h.cpu.efer.lma
  have h0rpl_bv : BitVec.extractLsb' 0 2
      (Segment_Selector.setRPL (X86.Runtime.sliceInclusive s.IA32_STAR 47 32) 0#2) = 0#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Segment_Selector.setRPL, x86_runtime, BitVec.getLsbD_extractLsb', hi, decide_true,
      Nat.zero_add, Bool.true_and, BitVec.getLsbD_zero]
    rw [getLsbD_setSlice _ _ _ _ _ (by omega)]
    simp [hi]
  have h0rpl : (BitVec.extractLsb' 0 2
      (Segment_Selector.setRPL (X86.Runtime.sliceInclusive s.IA32_STAR 47 32) 0#2)).toNat = 0 := by
    rw [h0rpl_bv]; rfl
  have hsys_eval : ∃ t : Cpu,
      (X86.Instructions.SYSCALL (BitVec.add s.RIP 2#64) (legacyContext s.DS)).run u3 = (.ok (), t) ∧
      t.Branch_Taken = true ∧ t.CPL = 0 ∧ t.RIP = s.IA32_LSTAR ∧
      t.GPR = Vector.set (Vector.set s.GPR 1 (BitVec.add s.RIP 2#64)) 11 s.RFLAGS ∧
      t.RFLAGS = BitVec.or (BitVec.and s.RFLAGS (BitVec.not s.IA32_FMASK)) 2#64 ∧
      t.CS.selector = Segment_Selector.setRPL (X86.Runtime.sliceInclusive s.IA32_STAR 47 32) 0#2 ∧
      t.SS.selector = BitVec.add (X86.Runtime.sliceInclusive s.IA32_STAR 47 32) 8#16 ∧
      t.external = s.external ∧ t.traceEventsRev = s.traceEventsRev ∧ t.CR3 = s.CR3 ∧
      FlatCode64 t.CS ∧ SyscallSegs t ∧ TrapKept s (finishStep (finishDecoded false t)) := by
    apply Exists.intro
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold X86.Instructions.SYSCALL
      spec_run [Data_Size_Of_Current_Mode => hdata64, In_64Bit_Mode => hmode3,
        X86.CR4.FRED => hfred _ rfl]
      rw [show u3.IA32_EFER.SCE = 1#1 from hsce]
      simp only [BitVec.reduceBEq, HAnd.hAnd, AndOp.and, strictAnd, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      spec_bind_rfl
      unfold X86.Instructions.Operations.SYSCALL
      have hcet1 : (CET.Is_Shadow_Stack_Enabled uNext.CPL).run uNext = (.ok false, uNext) :=
        cetIsShadowStackEnabled_run_of_cr4 uNext uNext.CPL
          (by change 0 ≤ s.CPL ∧ s.CPL ≤ 3; omega) cet
      have hcet2 : ∀ st : Cpu, st.CR4 = s.CR4 →
          (CET.Is_Shadow_Stack_Enabled
            ((BitVec.extractLsb' 0 2
              (Segment_Selector.setRPL (X86.Runtime.sliceInclusive s.IA32_STAR 47 32) 0#2)).toNat : Int)).run st =
          (.ok false, st) := fun st hst =>
        cetIsShadowStackEnabled_run_of_cr4 st _ (by rw [h0rpl]; decide) (hst ▸ cet)
      have hebr : ∀ st : Cpu, st.CR4 = s.CR4 →
          (Is_End_Branch_Enabled
            ((BitVec.extractLsb' 0 2
              (Segment_Selector.setRPL (X86.Runtime.sliceInclusive s.IA32_STAR 47 32) 0#2)).toNat : Int)).run st =
          (.ok false, st) := fun st hst =>
        isEndBranchEnabled_run_of_cr4 st _ (by rw [h0rpl]; decide) (hst ▸ cet)
      have hrcx_w : ∀ (st : Cpu) (v : BitVec 64),
          (RCX_write v).run st = (.ok (), { st with GPR := Vector.set st.GPR 1 v }) := fun _ _ => rfl
      have hr11_w : ∀ (st : Cpu) (v : BitVec 64),
          (R11_write v).run st = (.ok (), { st with GPR := Vector.set st.GPR 11 v }) := fun _ _ => rfl
      spec_run_until [X86.CR4.FRED => hfred _ rfl, Is_Canonical_Wrt_Paging_Mode => hcan,
        Set_Segment_Base => rfl,
        Segment_Descriptor.setLimit.partial => rfl, Segment_Descriptor.setA.partial => rfl,
        Segment_Descriptor.setR.partial => rfl, Segment_Descriptor.setConforming.partial => rfl,
        Segment_Descriptor.setCode.partial => rfl, Segment_Descriptor.setS.partial => rfl,
        Segment_Descriptor.setDPL.partial => rfl, Segment_Descriptor.setP.partial => rfl,
        Segment_Descriptor.setL.partial => rfl, Segment_Descriptor.setD.partial => rfl,
        Segment_Descriptor.setG.partial => rfl,
        CET.Is_Shadow_Stack_Enabled => hcet1,
        RCX_write => hrcx_w _ _, R11_write => hr11_w _ _]
      spec_run [Branch_Far => branchFar_run_ia32e _ _ _ hpe hlma,
        CET.Is_Shadow_Stack_Enabled => hcet2 _ rfl,
        Is_End_Branch_Enabled => hebr _ rfl,
        Set_Segment_Base => rfl,
        Segment_Descriptor.setLimit.partial => rfl, Segment_Descriptor.setA.partial => rfl,
        Segment_Descriptor.setR.partial => rfl, Segment_Descriptor.setConforming.partial => rfl,
        Segment_Descriptor.setCode.partial => rfl, Segment_Descriptor.setS.partial => rfl,
        Segment_Descriptor.setDPL.partial => rfl, Segment_Descriptor.setP.partial => rfl,
        Segment_Descriptor.setL.partial => rfl, Segment_Descriptor.setD.partial => rfl,
        Segment_Descriptor.setG.partial => rfl]
    · rfl
    · exact congrArg Int.ofNat h0rpl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · dsimp only
      refine flatCode64_of_reads _ ?_ ?_ ?_ ?_ rfl ?_
      all_goals try intro ε m _ _
      all_goals try simp (disch := first | decide | omega) only [readSlice_writeSlice_self,
        readSlice_writeSlice_of_disjoint]
      any_goals rfl
      exact .inl trivial
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h.ready.repeatClear.symm, rfl⟩
  obtain ⟨t, ht, hb, hc, hrip, hg, hf, hcs, hss, hm, htr, hcr, hflat, hsegs, hkept⟩ := hsys_eval
  rw [hadd2, ht] at hdec05
  rw [hdec05] at hdisp
  have hfetch : Fetch_And_Execute.run (beforeFetch s) = some (.ok (), finishDecoded false t) := by
    rw [hfe]
    exact completeDecoded_run_ok false _ hdisp
  have hstep := step_of_fetchAndExecute_branch s (finishDecoded false t) h.readyToStepCore
    hfetch (by simpa [finishDecoded] using hb)
  exact ⟨_, hstep, hc, by simpa [finishStep, finishDecoded, hb] using hrip,
    hg, hf, hcs, hss, hm, htr, hcr, hflat, hsegs, hkept⟩

section UserSyscall
open scoped X86.Machine.Hardware

theorem userSyscallStep (o : Ordinary r) (cov : r.Covered k)
    (m : letI := binding r k; MemoryModel Uart.Bus)
    (h : letI := binding r k; letI := m; ReadyToStep (stage r k))
    (hcpl : (stage r k).CPL = 3) (hsce : (stage r k).IA32_EFER.SCE = 1#1)
    (fred : (stage r k).CR4.FRED = 0) (cet : (stage r k).CR4.CET = 0)
    (pe : (stage r k).CR0.PE = 1) (pg : (stage r k).CR0.PG = 1)
    (pae : (stage r k).CR4.PAE = 1) (la57 : (stage r k).CR4.LA57 = 0)
    (lam : Prelude.ReportsCPUFeature (binding r k).processor (stage r k) CPUID_LAM_Encoding false)
    (lstar : (stage r k).IA32_LSTAR = 0x207070)
    (code : letI := binding r k; letI := m; BytesAt (stage r k) (stage r k).RIP [0x0f, 0x05])
    (limit : (stage r k).RIP.toNat + 2 ≤ m.limit) :
    NoIssue r k ∧ (r.Covered k → r.Covered (k+1)) ∧
    (stage r (k+1)).CPL = 0 ∧
    (stage r (k+1)).RIP = 0x207070 ∧
    (stage r (k+1)).CR3 = (stage r k).CR3 ∧
    reg (stage r (k+1)) 1 = BitVec.add (stage r k).RIP 2#64 ∧
    reg (stage r (k+1)) 11 = (stage r k).RFLAGS ∧
    (∀ j : BitVec 5, j ≠ 1 → j ≠ 11 → reg (stage r (k+1)) j = reg (stage r k) j) ∧
    (∀ x : Word, Protected x → (r.state (k+1)).cpu.external[x]? = (r.state k).cpu.external[x]?) ∧
    (∀ x : Word, Protected x → ((r.state k).cpu.external[x]?).isSome →
      ((r.state (k+1)).cpu.external[x]?).isSome) ∧
    FlatCode64 (stage r (k+1)).CS ∧
    SyscallSegs (stage r (k+1)) ∧
    (stage r (k+1)).CS.selector = Segment_Selector.setRPL (Runtime.sliceInclusive (stage r k).IA32_STAR 47 32) 0 ∧
    (stage r (k+1)).RFLAGS = BitVec.or (BitVec.and (stage r k).RFLAGS (BitVec.not (stage r k).IA32_FMASK)) 2#64 ∧
    TrapKept (stage r k) (stage r (k+1)) := by
  letI := binding r k
  letI := m
  have canonical : Is_Canonical_Wrt_Position (stage r k).IA32_LSTAR 48 = .ok true := by
    rw [lstar]; rfl
  obtain ⟨t, step, hcpl0, hrip, hgpr, hrfl, hcs, _, hext, _, hcr3, hflat, hsegs, hkept⟩ :=
    syscall_bus_step (stage r k) h hcpl hsce fred cet pe pg pae la57 lam canonical code limit
  obtain ⟨res, quiet, frameEq, liveEq⟩ := silentMachineStep o cov step hext
  have hnext := res.next o
  refine ⟨quiet, advanceCoverage res, by rw [hnext]; exact hcpl0,
    by rw [hnext, hrip, lstar], by rw [hnext]; exact hcr3,
    by change (stage r (k+1)).GPR[1] = _; rw [hnext, hgpr]; simp,
    by change (stage r (k+1)).GPR[11] = _; rw [hnext, hgpr]; simp,
    fun j n1 n11 => by
      change (stage r (k+1)).GPR[j.toNat] = (stage r k).GPR[j.toNat]
      rw [hnext, hgpr]
      have hn1 : j.toNat ≠ 1 := fun e => n1 (BitVec.eq_of_toNat_eq e)
      have hn11 : j.toNat ≠ 11 := fun e => n11 (BitVec.eq_of_toNat_eq e)
      rw [Vector.getElem_set_ne (h := hn11.symm), Vector.getElem_set_ne (h := hn1.symm)],
    frameEq, liveEq,
    by rw [hnext]; exact hflat,
    by rw [hnext]; exact hsegs,
    by rw [hnext]; exact hcs,
    by rw [hnext]; exact hrfl,
    by rw [hnext]; exact hkept.withExternal _⟩

end UserSyscall

end Trap
end JobChannel.HTTPS.Agent.Low
