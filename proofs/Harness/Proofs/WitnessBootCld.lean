import Harness.Proofs.WitnessBoot
import X86Proofs.Instructions.Cld.Generated.Flags.Step

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Witness
open X86Proofs X86 X86.Machine X86.UserProcess X86.Helpers
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution Harness.Spec.Runtime Device Low
open scoped X86.Machine.Hardware X86.Runtime.Syntax

namespace Entry

variable [Bindings]

omit [Bindings] in
private theorem beginScan (s : Cpu) (mode : In64BitMode s)
    (paging : s.CR0.extractLsb' 0 1 = 1#1) (lma : s.IA32_EFER.LMA = 1) :
    Initial_Instruction_Context.run s =
      (.ok {legacyContext s.DS with address_size := 32, operand_size := 32}, s) := by
  have read : (get : X86.Runtime.SpecM X86.Exception Cpu Cpu).run s = (.ok s,s) := rfl
  unfold Initial_Instruction_Context
  refine (specM_bind_run _ _ read).trans ?_
  have current : Current_Mode.run s = (.ok .IA32e_Mode,s) := by
    simp [Current_Mode,cr0PE_eq,get,getThe,liftM,bind,ExceptT.bind,ExceptT.run,ExceptT.mk,
      StateT.bind,ExceptT.bindCont,MonadStateOf.get,monadLift,MonadLift.monadLift,pure,
      ExceptT.pure,StateT.pure,StateT.get,ExceptT.lift,Functor.map,StateT.map,Bind.bind,
      x86_runtime,paging,lma]
  refine (specM_bind_run _ _ current).trans ?_
  exact (specM_bind_run _ _ mode).trans rfl

private theorem legacy (s : Cpu) (mode : In64BitMode s)
    (paging : s.CR0.extractLsb' 0 1 = 1#1) (lma : s.IA32_EFER.LMA = 1)
    (fetch : (Mem_Fetch s.RIP 8).run s = (.ok 0xFC,afterFetches s 1)) :
    (Decode_Legacy_Prefixes s.RIP).run s =
      some (.ok ({legacyContext s.DS with address_size := 32, operand_size := 32},
        0xFC,0),afterFetches s 1) := by
  have op : LegacyOpcode 0xFC := legacyOpcode_of_check _ ⟨by decide,by decide⟩
  have inv : ScanInv ({legacyContext s.DS with address_size := 32, operand_size := 32}) :=
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  unfold Decode_Legacy_Prefixes
  refine (partialSpecM_bind_run _ _
    (partialSpecM_liftTotal_run _ (beginScan s mode paging lma))).trans ?_
  refine (partialSpecM_bind_run (X86.Runtime.PartialLoop.forIn _ ?body) _ (s := s)
    (t := afterFetches s 1)
    (value := ({legacyContext s.DS with address_size := 32, operand_size := 32},
      X86.Runtime.InitializedBits.ofValue (size := 8) 0xFC, (0 : Int), false)) ?loop).trans ?_
  case loop =>
    refine Eq.trans ?_ (partialSpecM_loop_scan_run ?body (afterFetches s) [] 0xFC
      (prefixUpdate (PrefixSegments.ofState s)) ScanInv (fun c p hc => hc.update p)
      (fun _ _ _ lt _ => (Nat.not_lt_zero _ lt).elim) ?done _
      (X86.Runtime.InitializedBits.empty 8) inv)
    · rw [afterFetches_zero]
    case done =>
      intro c b _
      refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) s.RIP 0)) _
        (value := BitVec.add s.RIP 0#64) rfl).trans ?_
      have getByte : (Mem_Fetch (BitVec.add s.RIP 0#64) 8).run (afterFetches s 0) =
          (.ok 0xFC,afterFetches s 1) := by rw [afterFetches_zero,show BitVec.add s.RIP 0#64 = s.RIP from BitVec.add_zero _]; exact fetch
      refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ getByte)).trans ?_
      have hr := initializedBitsRead_ofValue_run 0xFC (afterFetches s 1)
      have test : (do
          let byte ← (X86.Runtime.InitializedBits.read
            (X86.Runtime.InitializedBits.ofValue (size := 8) 0xFC) :
            X86.Runtime.PartialSpecM X86.Exception Cpu (BitVec 8))
          pure ((BitVec.and byte 240#8) == 64#8)).run (afterFetches s 1) =
            some (.ok false, afterFetches s 1) :=
        (partialSpecM_bind_run _ _ hr).trans rfl
      refine (partialSpecM_bind_run _ _ test).trans ?_
      simp only [Bool.and_false,HAnd.hAnd,AndOp.and,strictAnd,Bool.false_eq_true,↓reduceIte]
      refine (partialSpecM_bind_run _ _ hr).trans ?_
      refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
        (decodeLegacyPrefix_run_of_scanOpcode 0xFC op.scanOpcode c _))).trans ?_
      rfl
  exact (partialSpecM_bind_run _ _ (initializedBitsRead_ofValue_run 0xFC _)).trans rfl

private theorem prefixes (s : Cpu) (mode : In64BitMode s)
    (paging : s.CR0.extractLsb' 0 1 = 1#1) (lma : s.IA32_EFER.LMA = 1)
    (fetch : (Mem_Fetch s.RIP 8).run s = (.ok 0xFC,afterFetches s 1)) :
    (Decode_Prefixes s.RIP).run s =
      some (.ok (legacyContext s.DS,.Map_Legacy_0,s.RIP,0xFC),afterFetches s 1) := by
  let ctx := {legacyContext s.DS with address_size := 32, operand_size := 32}
  have op : LegacyOpcode 0xFC := legacyOpcode_of_check _ ⟨by decide,by decide⟩
  have next : In64BitMode (afterFetches s 1) := mode.of_cs_lma_eq rfl rfl
  unfold Decode_Prefixes
  refine (partialSpecM_bind_run _ _ (legacy s mode paging lma fetch)).trans ?_
  refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _ (addressSize_scan ctx rfl _))).trans ?_
  refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) s.RIP 0)) _
    (value := BitVec.add s.RIP 0#64) rfl).trans ?_
  refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
    (scanByte_noExtendedPrefix 0xFC op.scanOpcode _ _))).trans ?_
  simp only [HAnd.hAnd,AndOp.and,strictAnd,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
    (operandSize_scan _ ⟨rfl,rfl,rfl,rfl,rfl⟩ _ next))).trans ?_
  refine (partialSpecM_bind_run (liftM (Std.Bits.Add_int (n := 64) s.RIP 0)) _
    (value := BitVec.add s.RIP 0#64) rfl).trans ?_
  refine (partialSpecM_bind_run _ _ (partialSpecM_liftTotal_run _
    (decodeLegacyMap_run_legacy0 _ 0xFC (by decide) _))).trans ?_
  rw [show BitVec.add s.RIP 0#64 = s.RIP from BitVec.add_zero _]
  rfl

private theorem decode (s t : Cpu) (mode : In64BitMode t)
    (fetch : (Mem_Fetch s.RIP 8).run s = (.ok 0xFC,t)) :
    (Decode_Legacy_0 s.RIP (legacyContext s.DS)).run s =
      some (.ok (),writeResult t (Operand.df : Operand 1) cldSpec (BitVec.add s.RIP 1#64)) := by
  rw [decodeLegacy0_run_of_opcodeFC _ _ _ _ rfl fetch mode]
  unfold Decode_Legacy_0_Opcode_FC
  apply congrArg some
  refine (specM_bind_run _ _ mode).trans ?_
  refine (specM_bind_run (Std.Bits.Zero 8) _ (s := t) (value := 0) rfl).trans ?_
  refine (specM_bind_run _ _ (s := t) (t := t)
    (by rw [selectLegacy0OpcodeFC_run_of_cld]; rfl)).trans ?_
  simp only [Int.reduceBEq,↓reduceIte]
  refine (specM_bind_run (liftM (Std.Bits.Add_int (n := 64) s.RIP 1)) _
    (value := BitVec.add s.RIP 1#64) rfl).trans ?_
  exact (specM_bind_run _ _ (cld_form _ _ _ rfl)).trans rfl

structure Landing (s : Cpu) : Prop where
  ready : ReadyToStepCore s
  pc : s.RIP = JobChannel.Startup.entry
  paging : s.CR0.extractLsb' 0 1 = 1#1
  msr : s.«MSRLIST::In_Process» = false
  scan : (Mem_Fetch s.RIP 8).run (beforeFetch s) = (.ok 0xFC,afterFetches (beforeFetch s) 1)
  opcode : (Mem_Fetch s.RIP 8).run (afterFetches (beforeFetch s) 1) =
    (.ok 0xFC,afterFetches (beforeFetch s) 2)

theorem cld {s : Cpu} (h : Landing s) :
    ∃ t, X86.Machine.step s = some (.next t) ∧ t.RIP = BitVec.add JobChannel.Startup.entry 1#64 ∧
      dfBit t.RFLAGS = 0 ∧ t.CPL = s.CPL ∧ t.external = s.external := by
  let a := beforeFetch s
  let b := afterFetches a 1
  let c := afterFetches a 2
  let result := writeResult c (Operand.df : Operand 1) cldSpec (BitVec.add s.RIP 1#64)
  have mode : In64BitMode a := in64BitMode_of_flatCode64 h.ready.cs h.ready.lma
  have inst : Fetch_And_Execute.run a = some (.ok (),finishDecoded false result) := by
    unfold Fetch_And_Execute
    rw [X86Proofs.accelerated_eq_self]
    unfold Fetch_And_Execute.source
    refine (partialSpecM_get_bind_run _ a).trans ?_
    refine (partialSpecM_bind_run _ _ (prefixes a mode h.paging h.ready.lma h.scan)).trans ?_
    have body := decode b c (mode.of_cs_lma_eq rfl rfl) h.opcode
    exact completeDecoded_run_ok false _ body
  have done := step_of_fetchAndExecute s (finishDecoded false result) h.ready inst
    (mode.of_cs_lma_eq rfl rfl)
  refine ⟨_,done,?_,?_,rfl,rfl⟩
  · change (if !false && !false && !s.«MSRLIST::In_Process» then
        BitVec.add s.RIP 1#64 else s.RIP) = _
    rw [h.msr,h.pc]
    rfl
  · exact dfBit_setSlice_df c.RFLAGS cldSpec

end Entry
end JobChannel.HTTPS.Agent.Witness
