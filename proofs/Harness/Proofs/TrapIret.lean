import Harness.Proofs.TrapSysret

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

def userCodeCache : Segment :=
  Kernel.Spec.Statement.mkBootSeg 0x2b#16 0x00AFFB000000FFFF#64 0#64 true false true false

def userStackCache : Segment :=
  Kernel.Spec.Statement.mkBootSeg 0x23#16 0x00CFF3000000FFFF#64 0#64 true true false false

structure HardwareFrame where
  rip : Word
  cs : Segment_Selector
  flags : Word
  rsp : Word
  ss : Segment_Selector

structure NullBaseCache (seg : Segment) : Prop where
  invalid : seg.descriptor_valid = some false
  base : ∃ addr : Word, Get_Segment_Base seg = .ok addr ∧
    Set_Segment_Base addr (nullDataSegment seg) = .ok seg

def iretFlags (old saved : RFLAGS_Type) : RFLAGS_Type :=
  let old := RFLAGS_Type.setCF old (RFLAGS_Type.CF saved)
  let old := RFLAGS_Type.setPF old (RFLAGS_Type.PF saved)
  let old := RFLAGS_Type.setAF old (RFLAGS_Type.AF saved)
  let old := RFLAGS_Type.setZF old (RFLAGS_Type.ZF saved)
  let old := RFLAGS_Type.setSF old (RFLAGS_Type.SF saved)
  let old := RFLAGS_Type.setTF old (RFLAGS_Type.TF saved)
  let old := RFLAGS_Type.setDF old (RFLAGS_Type.DF saved)
  let old := RFLAGS_Type.setOF old (RFLAGS_Type.OF saved)
  let old := RFLAGS_Type.setNT old (RFLAGS_Type.NT saved)
  let old := RFLAGS_Type.setRF old (RFLAGS_Type.RF saved)
  let old := RFLAGS_Type.setAC old (RFLAGS_Type.AC saved)
  let old := RFLAGS_Type.setID old (RFLAGS_Type.ID saved)
  let old := RFLAGS_Type.setIF old (RFLAGS_Type.IF saved)
  let old := RFLAGS_Type.setIOPL old (RFLAGS_Type.IOPL saved)
  let old := RFLAGS_Type.setVIF old (RFLAGS_Type.VIF saved)
  let old := RFLAGS_Type.setVIP old (RFLAGS_Type.VIP saved)
  old

def busIretReadState (s : Cpu) (o : X86.Runtime.Oracle) (n : Nat) : Cpu :=
  { s with oracle := o, traceEventsRev := List.replicate n ("isa.memory", "load") ++ s.traceEventsRev }

def busIretPopState (s : Cpu) : Cpu :=
  let t := afterFetches (beforeFetch s) 3
  { t with
    Next_IP := BitVec.add (BitVec.add s.RIP 1#64) 1#64
    Event_Blocked := { t.Event_Blocked with NMI_BLOCKED := false } }

def BusIretReads [Bindings] (s : Cpu) (f : HardwareFrame) (cs ss : Segment) : Prop :=
  let q := busIretPopState s
  let sp := stackPtr s
  ∃ a b c d : X86.Runtime.Oracle,
    (Emulate_Buffered_Stack_Return_Header 64 s.SS sp).run q =
      (.ok (f.rip, f.cs, f.flags, sp + 24#64), busIretReadState q a 3) ∧
    (Load_Segment_Descriptor f.cs s.CS false).run (busIretReadState q a 3) =
      (.ok cs, busIretReadState (busIretReadState q a 3) b 1) ∧
    (Emulate_Buffered_Stack_Return_Target_Pair .IRET_Stack 64 s.SS (sp + 24#64) cs f.rip).run
        (busIretReadState (busIretReadState q a 3) b 1) =
      (.ok (f.rsp, f.ss, sp + 40#64),
        busIretReadState (busIretReadState (busIretReadState q a 3) b 1) c 2) ∧
    (Iret_Load_Stack_Segment f.ss (Segment_Selector.RPL f.cs).toNat f.flags).run
        (busIretReadState (busIretReadState (busIretReadState q a 3) b 1) c 2) =
      (.ok ss, busIretReadState (busIretReadState (busIretReadState (busIretReadState q a 3) b 1) c 2) d 1)

structure BusNullDataCaches (s : Cpu) : Prop where
  ds : s.DS = nullDataSegment s.DS
  es : s.ES = nullDataSegment s.ES
  fs : NullBaseCache s.FS
  gs : NullBaseCache s.GS

structure IretHW [Bindings] (s : Cpu) (f : HardwareFrame) : Prop where
  reads : BusIretReads s f userCodeCache userStackCache
  caches : BusNullDataCaches s
  vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation
  nt : s.RFLAGS.extractLsb' 14 1 = 0
  la57 : s.CR4.extractLsb' 12 1 = 0
  fred : s.CR4.FRED = 0
  cet : s.CR4.CET = 0

private theorem bus_decodeLegacy0_CF [Bindings] (s u : Cpu) (ip : BitVec 64)
    (context : Instruction_Context) (hrex2 : context.rex2_prefix_present = false)
    (hfetch : (Mem_Fetch ip 8).run s = (.ok 0xCF#8, u)) (hmode : In64BitMode u) :
    (Decode_Legacy_0 ip context).run s = some ((Decode_Legacy_0_Opcode_CF ip context).run u) := by
  unfold Decode_Legacy_0
  rw [ite_eq_right (fun h => Bool.false_ne_true (hrex2.symm.trans h))]
  rw [partialSpecM_liftTotal_bind_run _ _ hfetch]
  rw [partialSpecM_liftTotal_bind_run _ _ hmode]
  rfl

private theorem bus_decodeLegacy0OpcodeCF_iretq [Bindings] (s : Cpu) (ip : BitVec 64)
    (context : Instruction_Context) (hrexw : context.rex_w = 1#1) (hmode : In64BitMode s) :
    (Decode_Legacy_0_Opcode_CF ip context).run s =
      (X86.Instructions.IRETQ (BitVec.add ip 1#64) context).run s := by
  unfold Decode_Legacy_0_Opcode_CF
  rw [specM_bind_run _ _ hmode]
  have hz : (Std.Bits.Zero 8 : X86.Runtime.SpecM X86.Exception Cpu (BitVec 8)).run s = (.ok 0#8, s) := rfl
  rw [specM_bind_run _ _ hz]
  have hsel : Select_Legacy_0_Opcode_CF context true 0#8 = Except.ok 2 := by
    simp [Select_Legacy_0_Opcode_CF, hrexw, x86_runtime, pure, Except.pure,
      HAnd.hAnd, AndOp.and, strictAnd]
  refine (specM_bind_run _ _ (s := s) (t := s) (value := 2) (by rw [hsel]; rfl)).trans ?_
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) ip 1)) _ (s := s) rfl).trans ?_
  exact specM_bind_pure_unit_run _ s

private theorem bus_invalidateNullSegment (seg : Segment) (rpl : BitVec 2)
    (invalid : seg.descriptor_valid = some false) :
    Invalidate_Inaccessible_Data_Segment rpl seg = .ok (nullDataSegment seg) := by
  unfold Invalidate_Inaccessible_Data_Segment; rw [invalid]; rfl

set_option maxHeartbeats 5000000 in
attribute [local irreducible] Get_Segment_Base Set_Segment_Base
  Invalidate_Inaccessible_Data_Segment in
private theorem bus_invalidateNullCaches [Bindings] (s : Cpu) (rpl : BitVec 2)
    (h : BusNullDataCaches s) (flat : FlatCode64 s.CS) (lma : s.IA32_EFER.LMA = 1) :
    (Invalidate_Inaccessible_Data_Segments rpl).run s = (.ok (), s) := by
  have inv (seg : Segment) (empty : seg = nullDataSegment seg) :
      Invalidate_Inaccessible_Data_Segment rpl seg = .ok seg :=
    (bus_invalidateNullSegment seg rpl (congrArg (·.descriptor_valid) empty)).trans
      (congrArg Except.ok empty.symm)
  obtain ⟨fs, readFS, restoreFS⟩ := h.fs.base
  obtain ⟨gs, readGS, restoreGS⟩ := h.gs.base
  have mode : In64BitMode { s with FS := nullDataSegment s.FS, GS := nullDataSegment s.GS } :=
    in64BitMode_of_flatCode64 flat lma
  unfold Invalidate_Inaccessible_Data_Segments
  spec_run [Get_Segment_Base => by first | exact readFS | exact readGS,
    Invalidate_Inaccessible_Data_Segment => by first
      | exact inv _ h.ds | exact inv _ h.es
      | exact bus_invalidateNullSegment _ rpl h.fs.invalid
      | exact bus_invalidateNullSegment _ rpl h.gs.invalid,
    In_64Bit_Mode => mode, X86.Runtime.readInitialized => rfl,
    Set_Segment_Base => by first | exact restoreFS | exact restoreGS]

private theorem userCodeCache_flat : FlatCode64 userCodeCache := by
  refine flatCode64_of_reads userCodeCache ?_ ?_ ?_ ?_ rfl (.inl rfl)
  all_goals intro ε m _ _; rfl

set_option maxHeartbeats 3000000 in
theorem iretq_bus_step [Bindings] [model : MemoryModel Uart.Bus] (s : Cpu) (f : HardwareFrame)
    (h : ReadyToStep s) (kernel : s.CPL = 0)
    (hcode : BytesAt s s.RIP [0x48, 0xcf]) (hlow : s.RIP.toNat + 2 ≤ model.limit)
    (fcs : f.cs = 0x2b#16) (fss : f.ss = 0x23#16)
    (lowRip : f.rip.toNat < 2^47)
    (hw : IretHW s f) :
    ∃ t : Cpu, Machine.step s = some (.next t) ∧ t.RIP = f.rip ∧ t.CPL = 3 ∧
      t.GPR = Vector.set s.GPR 4 f.rsp ∧ t.RFLAGS = iretFlags s.RFLAGS f.flags ∧
      t.CS = userCodeCache ∧ t.SS = userStackCache ∧ t.CR3 = s.CR3 ∧ t.external = s.external := by
  let u3 := afterFetches (beforeFetch s) 3
  let uNext : Cpu := { u3 with Next_IP := BitVec.add (BitVec.add s.RIP 1#64) 1#64 }
  let q := busIretPopState s
  obtain ⟨oh, oc, op, os, header, des, pair, stack⟩ := hw.reads
  let H := busIretReadState q oh 3
  let C := busIretReadState H oc 1
  let P := busIretReadState C op 2
  let S := busIretReadState P os 1
  let dpl : Int := (Segment_Selector.RPL f.cs).toNat
  let t : Cpu := { S with
    Branch_Taken := true
    RIP := f.rip
    CS := userCodeCache
    SS := userStackCache
    CPL := dpl
    GPR := Vector.set S.GPR 4 f.rsp
    RFLAGS := iretFlags S.RFLAGS f.flags }
  have hpe := (MemoryModel.fetchReady_cr0 h.fetchReady).pe
  have hlma := h.cpu.efer.lma
  have modeH : In64BitMode H := in64BitMode_of_flatCode64 h.cpu.cs hlma
  have mode3 : In64BitMode u3 := in64BitMode_of_flatCode64 h.cpu.cs hlma
  have hF (v : Cpu) (eq : v.CR4 = s.CR4) :
      (X86.CR4.FRED : X86.Runtime.SpecM X86.Exception Cpu (BitVec 1)).run v = (.ok 0#1, v) := by
    change (Except.ok (v.CR4.extractLsb' 32 1), v) = _; rw [eq]; exact congrArg (fun b => (Except.ok b, v)) hw.fred
  have canonical : Is_Canonical_Wrt_Position f.rip 48 = .ok true := by
    change (if (f.rip.extractLsb' 47 1 == 0#1) then
        Except.ok (f.rip.extractLsb' 48 16 == 0#16)
      else Except.ok (f.rip.extractLsb' 48 16 == BitVec.allOnes 16)) = _
    have b47 : f.rip.extractLsb' 47 1 = 0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      change f.rip.toNat / 2^47 % 2 = 0; omega
    have b48 : f.rip.extractLsb' 48 16 = 0 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      change f.rip.toNat / 2^48 % 2^16 = 0; omega
    rw [b47, b48]; rfl
  have pop : (Iret_Pop_RIP_CS_Flags 64).run q = (.ok (f.rip, f.cs, f.flags, stackPtr s + 24#64), H) := by
    unfold Iret_Pop_RIP_CS_Flags
    spec_bind_rfl; spec_bind_rfl; spec_bind_rfl!; spec_bind_with header; spec_bind_rfl; spec_bind_rfl
    have allbits : X86.Runtime.assignSlice H.RFLAGS 0 64 f.flags = f.flags := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; unfold X86.Runtime.assignSlice
      rw [getLsbD_setSlice _ _ _ _ _ hi]
      change (if 0 ≤ i ∧ i < 64 then f.flags.getLsbD (i - 0) else _) = _
      rw [ite_eq_left ⟨Nat.zero_le _, hi⟩, Nat.sub_zero]
    change (Except.ok (BitVec.ofNat 64 f.rip.toNat, f.cs, X86.Runtime.assignSlice H.RFLAGS 0 64 f.flags, _), H) = _
    rw [allbits]; simp
  have csNonNull : Is_Null_Segment_Selector f.cs = .ok false := by rw [fcs]; rfl
  have ssNonNull : Is_Null_Segment_Selector f.ss = .ok false := by rw [fss]; rfl
  have csCode : Is_Code_Segment userCodeCache = .ok true := rfl
  have csValid : Is_Valid_Code_Segment userCodeCache (Segment_Selector.RPL f.cs).toNat = .ok true := by
    rw [fcs]; rfl
  have csL : (Segment_Descriptor.L.partial userCodeCache.descriptor : X86.Runtime.SpecM X86.Exception Cpu (BitVec 1)).run C = (.ok 1#1, C) := rfl
  have csD : (Segment_Descriptor.D.partial userCodeCache.descriptor : X86.Runtime.SpecM X86.Exception Cpu (BitVec 1)).run C = (.ok 0#1, C) := rfl
  have csP : (Segment_Descriptor.P.partial userCodeCache.descriptor : X86.Runtime.SpecM X86.Exception Cpu (BitVec 1)).run C = (.ok 1#1, C) := rfl
  have csA : (Segment_Descriptor.A.partial userCodeCache.descriptor : X86.Runtime.SpecM X86.Exception Cpu (BitVec 1)).run S = (.ok 1#1, S) := rfl
  have csSel : userCodeCache.selector = f.cs := by rw [fcs]; rfl
  have check : (Emulate_Stack_Return_CS_Check .IRET_Header f.cs).run H = (.ok (), H) := by
    unfold Emulate_Stack_Return_CS_Check
    spec_run_until [Is_Null_Segment_Selector => csNonNull]
    rw [show H.CPL = 0 from kernel]; simp [X86.Runtime.Unsigned]; rfl
  have ce0 : (CET.Is_Shadow_Stack_Enabled 0).run C = (.ok false, C) :=
    cetIsShadowStackEnabled_run_of_cr4 C 0 (by decide) hw.cet
  have ceD : (CET.Is_Shadow_Stack_Enabled dpl).run C = (.ok false, C) :=
    cetIsShadowStackEnabled_run_of_cr4 C dpl (by dsimp [dpl]; rw [fcs]; decide) hw.cet
  have target : (Emulate_Iret_Target_Check userCodeCache f.rip true).run S = (.ok (), S) := by
    unfold Emulate_Iret_Target_Check
    have l : (X86.CR4.LA57 : X86.Runtime.SpecM X86.Exception Cpu (BitVec 1)).run S = (.ok 0#1, S) :=
      congrArg (fun b => (Except.ok b, S)) hw.la57
    spec_run [X86.CR4.LA57 => l, Is_Canonical_Wrt_Position => canonical]
  have readRPL : (Segment_Selector.RPL.partial (X86.Runtime.InitializedBits.ofValue f.cs) :
      X86.Runtime.SpecM X86.Exception Cpu (BitVec 2)).run H = (.ok (Segment_Selector.RPL f.cs), H) := rfl
  have hval : (X86.Instructions.IRETQ (BitVec.add (BitVec.add s.RIP 1#64) 1#64)
      (rexContext s.DS (0x48 : UInt8).toBitVec)).run u3 = (.ok (), t) := by
    unfold X86.Instructions.IRETQ
    spec_bind_rfl
    change (X86.Instructions.Operations.IRET 64).run uNext = _
    unfold X86.Instructions.Operations.IRET
    spec_run_until [Serialize_Instructions => rfl, Current_Mode => currentMode_run_ia32e uNext hpe hlma]
    rw [show (uNext.VMX_Operation_Mode == VMX_Operation_Type.VMX_Non_Root) = false by
      change (s.VMX_Operation_Mode == _) = false; rw [hw.vmx]; rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]; spec_bind_rfl
    change (do let nt ← X86.RFLAGS.NT; _ : X86.Runtime.SpecM X86.Exception Cpu Unit).run q = _
    have n : (X86.RFLAGS.NT : X86.Runtime.SpecM X86.Exception Cpu (BitVec 1)).run q = (.ok 0#1, q) :=
      congrArg (fun b => (Except.ok b, q)) hw.nt
    rw [specM_bind_run _ _ n]
    simp only [BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [specM_bind_run _ _ pop, specM_bind_run _ _ (hF H rfl), specM_bind_run _ _ readRPL]
    spec_bind_rfl
    simp only [BitVec.reduceBEq, HAnd.hAnd, AndOp.and, strictAnd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    spec_bind_rfl
    change (Iret_Protected_Or_IA32e_Mode 64 f.cs f.rip f.flags (stackPtr s + 24#64)).run H = _
    unfold Iret_Protected_Or_IA32e_Mode
    spec_run_until [In_64Bit_Mode => modeH, Emulate_Stack_Return_CS_Check => check,
      Load_Segment_Descriptor => des, Is_Code_Segment => csCode, Is_Valid_Code_Segment => csValid,
      Segment_Descriptor.L.partial => csL, Segment_Descriptor.D.partial => csD,
      Segment_Descriptor.P.partial => csP, Is_64Bit_Code_Segment => userCodeCache_flat.is64Bit C hlma,
      X86.CR4.FRED => hF C rfl]
    rw [show C.CPL = 0 from kernel]
    spec_run_until [CET.Is_Shadow_Stack_Enabled => by first | exact ce0 | exact ceD,
      Emulate_Buffered_Stack_Return_Target_Pair => pair]
    have ze : BitVec.ofNat (Int.toNat 64) f.rsp.toNat = f.rsp := BitVec.eq_of_toNat_eq (by simp)
    try rw [ze]
    spec_run_until [Is_Null_Segment_Selector => ssNonNull]
    simp only [HAnd.hAnd, AndOp.and, strictAnd, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    spec_run_until [Iret_Load_Stack_Segment => stack,
      Emulate_Iret_Target_Check => target, Segment_Descriptor.A.partial => csA]
    conv => lhs; arg 1; rw [show S.CPL = 0 from kernel]
    have ge (x : BitVec 2) : decide ((0 : Int) ≤ X86.Runtime.Unsigned x) = true := by
      change decide ((0 : Int) ≤ (x.toNat : Int)) = true; simp
    rw [ge]
    have rspW (v : Cpu) (val : Word) : (RSP_write val).run v = (.ok (), { v with GPR := Vector.set v.GPR 4 val }) := rfl
    spec_run_until [Branch_Far => branchFar_run_ia32e _ userCodeCache f.rip hpe hlma, RSP_write => rspW _ _]
    rw [csSel]
    have up' : (0 : Int) < X86.Runtime.Unsigned (Segment_Selector.RPL f.cs) := by rw [fcs]; decide
    simp only [up', decide_true, ↓reduceIte]
    refine Eq.trans ?_ (bus_invalidateNullCaches t (Segment_Selector.RPL f.cs)
      ⟨hw.caches.ds, hw.caches.es, hw.caches.fs, hw.caches.gs⟩ userCodeCache_flat hlma)
    apply congrArg (fun st => (Invalidate_Inaccessible_Data_Segments (Segment_Selector.RPL f.cs)).run st)
    dsimp only [t, dpl, iretFlags]
    congr 1
    all_goals first | rfl | exact ze
  have rex48 : RexPrefix (0x48 : UInt8).toBitVec := by simp [RexPrefix]
  have fe := fetchAndExecute_scan_legacy0 s h [0x48] 0xcf [] (by simp [rex48.scanPrefix])
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) (by decide) hcode hlow
  simp only [List.length_cons, List.length_nil, Nat.zero_add, scanContext_rex s.DS (PrefixSegments.ofState s) rex48] at fe
  have fetch := memFetch_run_of_bytesAt (beforeFetch s) 2 h.fetchReady (bytes := [0x48, 0xcf])
    (by exact hcode) hlow 1 (by decide) (by decide)
  have dispatch := bus_decodeLegacy0_CF (afterFetches (beforeFetch s) 2) u3 (s.RIP.add 1#64)
    (rexContext s.DS (0x48 : UInt8).toBitVec) rfl fetch mode3
  have dec := bus_decodeLegacy0OpcodeCF_iretq u3 (s.RIP.add 1#64) (rexContext s.DS (0x48 : UInt8).toBitVec) rfl mode3
  rw [hval] at dec; rw [dec] at dispatch
  have execute : Fetch_And_Execute.run (beforeFetch s) = some (.ok (), finishDecoded false t) := by
    rw [fe]; exact completeDecoded_run_ok false _ dispatch
  have br : (finishDecoded false t).Branch_Taken = true := rfl
  have hcpl3 : dpl = 3 := by dsimp [dpl]; rw [fcs]; rfl
  exact ⟨finishStep (finishDecoded false t), step_of_fetchAndExecute_branch s _ h.readyToStepCore execute br,
    by simp [finishStep, finishDecoded, t], hcpl3, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem iretqStep (o : Ordinary r) (h : Reached r k root 0x2071c6) (f : HardwareFrame)
    (fcs : f.cs = 0x2b#16) (fss : f.ss = 0x23#16) (lowRip : f.rip.toNat < 2^47)
    (hw : @IretHW (binding r k) (stage r k) f)
    (part : Slice 0x2071c6 [0x48, 0xcf]) :
    UserLanded r k (k+1) root NoMask ∧
    (stage r (k+1)).RIP = f.rip ∧
    reg (stage r (k+1)) 4 = f.rsp ∧
    (∀ j : BitVec 5, j ≠ 4 → reg (stage r (k+1)) j = reg (stage r k) j) ∧
    (stage r (k+1)).RFLAGS = iretFlags (stage r k).RFLAGS f.flags ∧
    (stage r (k+1)).CS = userCodeCache ∧ (stage r (k+1)).SS = userStackCache := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  have hcode := (part.fetch h.code).bytesAt
  rw [← h.pc] at hcode
  obtain ⟨t, step, hrip, hcpl3, hgpr, hrfl, hcs, hss, hcr3, hext⟩ :=
    iretq_bus_step (stage r k) f h.ready.toReady h.ready.kernel hcode
      (by rw [h.pc]; change (0x2071c6 : Word).toNat + 2 ≤ 2 ^ 32; decide) fcs fss lowRip hw
  obtain ⟨res, quiet, frameEq, liveEq⟩ := silentMachineStep o h.covered step hext
  have hnext := res.next o
  refine ⟨⟨Nat.le_succ _, fun j lo hi => by rw [show j = k by omega]; exact quiet,
    fun j lo hi x xlo _ => by rw [show j = k by omega]; exact frameEq x (.inl (by omega)),
    fun x hx _ => frameEq x hx, liveEq,
    by rw [hnext]; exact hcpl3,
    by rw [hnext]; exact hcr3.trans h.ready.cr3eq,
    by rw [hnext, hrip]; exact lowRip,
    by rw [hnext, hcs]; exact userCodeCache_flat, advanceCoverage res h.covered⟩,
    by rw [hnext]; exact hrip,
    by change (stage r (k+1)).GPR[4] = f.rsp; rw [hnext, hgpr]; simp,
    fun j ne4 => by
      change (stage r (k+1)).GPR[j.toNat] = (stage r k).GPR[j.toNat]
      rw [hnext, hgpr]
      have hne : j.toNat ≠ 4 := fun h => ne4 (BitVec.eq_of_toNat_eq h)
      rw [Vector.getElem_set_ne (h := hne.symm)],
    by rw [hnext]; exact hrfl,
    by rw [hnext]; exact hcs,
    by rw [hnext]; exact hss⟩

end Trap
end JobChannel.HTTPS.Agent.Low
