import Kernel.Proofs.BusRet

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified.Ret
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct Kernel.Proofs.Direct.UserStepBus
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped)
open X86.UserProcess (codeRange)
open scoped X86.Machine.Hardware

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
    (hw : UserState.Hardware inst i s) (v : Addr) (canonical : UserAccess.canonical48 v = true)
    (pop : (Instructions.Operations.POP 64).run s =
      (.ok (v,stackPtr s + BitVec.ofNat 64 8),dataAccess s "load")) :
    (Instructions.Operations.RET_NEAR 64 64 0).run s = (.ok (), retTo s v) := by
  rw [pop_eq_read] at pop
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

theorem bus :
  ∀ [inst : Bindings] {live : JobChannel.Startup.Window.Present} {i : Fin 16} (s : BusCpu) (A : AddressSpace),
    letI := @userFetchModel inst live i
    IRQ.Armed s → UserRun.SlotBacked s.external.ram i → s.SS.is_stack = some true →
    s.SS.is_code.isSome → s.SS.is_64bit_mode_data_segment.isSome →
    @CodeIn Uart.Bus _ (userLayout live i) (codeRange s.RIP [0xC3]) s →
    (∀ j < 8, IsMapped live ((stackPtr s).toNat + j)) →
    (∀ j < 8, A.vaToPa (stackPtr s + BitVec.ofNat 64 j) =
      some (slotByte i ((stackPtr s).toNat + j))) →
    UserAccess.canonical48 (stackTop (viewOf A s)) = true →
    ∃ t, X86.Machine.step s = some (.next t) ∧ IRQ.Armed t ∧
      t.RFLAGS = s.RFLAGS ∧ t.ZMM = s.ZMM ∧ t.MXCSR = s.MXCSR ∧ t.external = s.external ∧
      @Effect.Holds Uart.Bus _ (userLayout live i) (retEffect (viewOf A s)) s t := by
  intro inst live i s A
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro ready backed stack code data hc mapped cov canonical
  let v := stackTop (viewOf A s)
  let ip := BitVec.add s.RIP 1#64
  let z := withNextIP (afterFetches (beforeFetch s) 2) ip
  have fixed : fixedPart z = fixedPart s := by
    simp only [z,withNextIP,fixedPart,afterFetches,beforeFetch,resetStepFields]
  have model : Ready inst live i s := ready.model
  have hz : UserState.Hardware inst i z := model.hw.transfer fixed (Frame.refl _)
  have pop := popOperation (A := A) hz model.window backed stack code data mapped cov
  have op := retOperation hz v canonical pop
  have step := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.ret_step_of_run s ready stack
    hc.bytesAt (hc.below (by simp) (by simp)) v op
  have fr := retFrame s ip v
  refine ⟨_,step,armed_of_fixedPart ready fr.rest rfl,rfl,rfl,rfl,rfl,?_,?_,trivial,fr⟩
  · rfl
  · exact Operand.read_afterStep_ret_rsp s 1 ip

end JobChannel.HTTPS.Agent.ProcessTools.Certified.Ret
