import Kernel.Proofs.BusRetSpec
import Kernel.Proofs.UserStepBusPop
import Kernel.Proofs.PrepNmiUserInstrNear
import Kernel.Proofs.UserInstrCanonical

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def retTo {σ : Type} [PhysicalMemory σ] (s : X86.State σ) (v : Addr) : X86.State σ :=
  (Operand.reg 4 : Operand 64).write
    { dataAccess s "load" with RIP := v, Branch_Taken := true } (stackPtr s + 8)

section Decode
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

omit events in
private theorem retForm_of_run (s : X86.State σ) (ip : Addr) (ctx : Instruction_Context)
    (mode : ctx.is_mode64 = true) (lock : ctx.lock_prefix_present = false)
    (hmode : In64BitMode s) (hss : s.SS.is_stack = some true) (v : Addr)
    (run : (Instructions.Operations.RET_NEAR 64 64 0).run (withNextIP s ip) =
      (.ok (), retTo (withNextIP s ip) v)) :
    (Instructions.RET_NEAR ip ctx).run s = (.ok (), retTo (withNextIP s ip) v) := by
  have hcontext : ({ ctx with is_mode64 := true, lock_prefix_present := false } :
      Instruction_Context) = ctx := by
    cases ctx
    simp_all
  rw [← hcontext]
  have hsas : (Stack_Address_Size s.SS).run s = (.ok 64, s) :=
    stackAddressSize_run_of_stack s _ hss hmode
  unfold Instructions.RET_NEAR
  spec_run [MonadState.get => get_run _, Stack_Address_Size => hsas,
    Instructions.Operations.RET_NEAR => run]

theorem ret_step_of_run [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (hss : s.SS.is_stack = some true) (hcode : BytesAt s s.RIP [0xC3])
    (hlow : s.RIP.toNat + 1 ≤ memoryLimit σ) (v : Addr)
    (run : (Instructions.Operations.RET_NEAR 64 64 0).run
        (withNextIP (afterFetches (beforeFetch s) 2) (BitVec.add s.RIP 1#64)) =
      (.ok (), retTo (withNextIP (afterFetches (beforeFetch s) 2) (BitVec.add s.RIP 1#64)) v)) :
    X86.Machine.step s translation events = some (.next (afterStep s 1 fun t =>
      retTo (withNextIP t (BitVec.add s.RIP 1#64)) v)) := by
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP [0xC3] := hcode
  have mode : In64BitMode (afterFetches (beforeFetch s) 2) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have features : DecoderFeatures (afterFetches (beforeFetch s) 2) :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      h.features
  have fetch : (Mem_Fetch s.RIP 8).run (afterFetches (beforeFetch s) 1) =
      (.ok 0xC3, afterFetches (beforeFetch s) 2) := by
    have := memFetch_run_of_bytesAt (beforeFetch s) 1 h.fetchReady hc hlow 0 (by simp) (by decide)
    rwa [show BitVec.add (beforeFetch s).RIP (BitVec.ofNat 64 0) = (beforeFetch s).RIP
      from BitVec.add_zero _] at this
  have decoded := decodeLegacy0_run_of_opcodeC3 _ _ _ (legacyContext s.DS) rfl fetch mode
  rw [decodeLegacy0OpcodeC3_run_of_ret _ _ _ mode features,
    retForm_of_run _ _ _ rfl rfl mode hss v run] at decoded
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_none_legacy0 s _ h 0xC3 [] (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
    hcode hlow decoded (mode.of_cs_lma_eq rfl rfl)

end Decode

irq_rule Kernel.Proofs.Direct.UserStepBus.ret_step_of_run

private theorem pop_eq_read [Bindings] (s : BusCpu) :
    (Instructions.Operations.POP 64).run s = (Pop_Stack s.SS (stackPtr s) 64 64).run s := by
  unfold Instructions.Operations.POP
  spec_run_until [MonadState.get => get_run _, RSP => rsp_run _]
  cases read : (Pop_Stack s.SS (stackPtr s) 64 64).run s with
  | mk res t =>
    cases res with
    | error e => exact specM_bind_run_error _ _ read
    | ok pair => exact (specM_bind_run _ _ read).trans rfl

private theorem retOperation [inst : Bindings] {i : Fin 16} {s : BusCpu}
    (hw : UserState.Hardware inst i s) (v : Addr) (low : v.toNat < 2^47)
    (pop : (Instructions.Operations.POP 64).run s =
      (.ok (v,stackPtr s + BitVec.ofNat 64 8),dataAccess s "load")) :
    (Instructions.Operations.RET_NEAR 64 64 0).run s = (.ok (), retTo s v) := by
  rw [pop_eq_read] at pop
  have canonical : UserAccess.canonical48 v = true := Except.ok.inj
    ((UserAccess.position v).symm.trans ((RunNmi.canonical48 v).mpr (.inl low)))
  have hw' : UserState.Hardware inst i (dataAccess s "load") :=
    hw.transfer rfl (Frame.refl _)
  have checked := UserInstr.check_target hw'.machine hw'.flat v
  rw [canonical] at checked
  have ok := UserInstr.Branch.Returned.checked (imm := 0) (r := .ok ()) pop rfl rfl checked
  have run := ok.run hw.machine hw.cpl
  change (Instructions.Operations.RET_NEAR 64 64 0).run s =
    (.ok (), UserInstr.Branch.moved (dataAccess s "load") v
      (stackPtr s + BitVec.ofNat 64 8 + (0 : BitVec 64))) at run
  have unchanged : stackPtr s + BitVec.ofNat 64 8 + (0 : BitVec 64) =
      stackPtr s + BitVec.ofNat 64 8 := BitVec.add_zero _
  rw [unchanged] at run
  exact run

private theorem retFrame [MemoryLayout Uart.Bus] (s : BusCpu) (ip v : Addr) :
    AgreesExcept [.reg 4,.rip] s (afterStep s 1 fun t => retTo (withNextIP t ip) v) := by
  have h := AgreesExcept.afterStep_ret s 1 ip
  refine ⟨?_,h.memory,h.rest,h.grow⟩
  intro c hc hm
  cases c with
  | rip => exact absurd (by simp) hc
  | _ => exact h.agree _ hc hm

theorem ret : RetC3 := by
  intro inst live i s A
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro ready backed stack code data hc mapped cov low
  let v := stackTop (viewOf A s)
  let ip := BitVec.add s.RIP 1#64
  let z := withNextIP (afterFetches (beforeFetch s) 2) ip
  have fixed : fixedPart z = fixedPart s := by
    simp only [z,withNextIP,fixedPart,afterFetches,beforeFetch,resetStepFields]
  have model : Ready inst live i s := ready.model
  have hz : UserState.Hardware inst i z := model.hw.transfer fixed (Frame.refl _)
  have pop := popOperation (A := A) hz model.window backed stack code data mapped cov
  have op := retOperation hz v low pop
  have step := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.ret_step_of_run s ready stack
    hc.bytesAt (hc.below (by simp) (by simp)) v op
  have fr := retFrame s ip v
  refine ⟨_,step,armed_of_fixedPart ready fr.rest rfl,rfl,rfl,rfl,rfl,?_,?_,trivial,fr⟩
  · rfl
  · exact Operand.read_afterStep_ret_rsp s 1 ip

end Kernel.Proofs.Direct.UserStepBus
