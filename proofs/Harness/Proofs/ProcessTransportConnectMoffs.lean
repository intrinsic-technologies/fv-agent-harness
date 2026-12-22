import Harness.Proofs.ProcessSlotCore
import Harness.Proofs.ProcessSlotForms
import Harness.Proofs.ProcessSlotStore
import Kernel.Proofs.UserInstrMoffs
import X86Proofs.Instructions.Mov.Generated.MoffsLoad.Triple

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Helpers X86.Machine X86Proofs
open X86.UserProcess (codeRange)
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin input bindAt BusCpu)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

namespace Moffs
open Kernel.Proofs.Direct Kernel.Proofs.Direct.UserStepBus
open Kernel.Spec.Machine (AddressSpace)

irq_rule X86Proofs.decodeLegacy0_run_of_A1_moffs

private theorem loadForm [Bindings] (s t : BusCpu) (ip : BitVec 64)
    (ctx : Instruction_Context) (size : ctx.operand_size = 64)
    (addr : ctx.address_size = 64) (lock : ctx.lock_prefix_present = false)
    (seg : Segment) (lin next v : BitVec 64)
    (offset : (Direct_Memory_Offset 64 ctx ip).run s = (.ok (seg,lin,next),t))
    (read : (Logical_Mem_Read seg lin 64 .Memory_Read .Normal_Alignment false).run t =
      (.ok v,dataAccess t "load")) :
    (X86.Instructions.MOV_OrAX_MEMv ip ctx).run s =
      (.ok (),writeResult (dataAccess t "load") (.reg 0 : Operand 64) (movSpec v) next) := by
  have context :
      {ctx with operand_size := 64, address_size := 64, lock_prefix_present := false} = ctx := by
    cases ctx
    simp_all
  rw [← context]
  have rip : Handle_RIP_Relative_Address 64 false lin next = .ok lin := by
    rw [handleRIPRelativeAddress64_run]
    rfl
  unfold X86.Instructions.MOV_OrAX_MEMv
  refine (specM_bind_run _ _ offset).trans ?_
  simp only [rip,writeResult]
  spec_run [
    Logical_Mem_Read => read,
    Write_RAX => writeRAX_run_of_nat _ 64 (by decide) _]

/-- At the fixed profile addresses the optional LAM transformation leaves the offset
unchanged, independently of the physical CPU's answer to the LAM feature query. -/
private theorem directOffset [inst : Bindings] (s : BusCpu) (lin : BitVec 64)
    (canonical : LAM_Canonicalize_Effective_Address (BitVec.ofNat 64 lin.toNat) = .ok lin)
    {i : Fin 16} (hw : UserState.Hardware inst i (afterFetches (beforeFetch s) 11))
    (fetch : (Mem_Fetch (BitVec.add s.RIP 2#64) 64).run (afterFetches (beforeFetch s) 3) =
      (.ok lin,afterFetches (beforeFetch s) 11)) :
    (Direct_Memory_Offset 64 (rexContext s.DS 0x48) (BitVec.add s.RIP 2#64)).run
        (afterFetches (beforeFetch s) 3) =
      (.ok (nullDataSegment s.DS,lin,BitVec.add s.RIP 10#64),afterFetches (beforeFetch s) 11) := by
  let t := afterFetches (beforeFetch s) 11
  obtain ⟨lam,feat⟩ := hw.machine.env.features t CPUID_LAM_Encoding
  have cpu : (CPUID_LAM : Runtime.SpecM X86.Exception BusCpu Bool).run t = (.ok lam,t) := by
    unfold CPUID_LAM
    exact readCPUIDFeature_run feat
  have val : BitVec.ofNat 64 lin.toNat = lin := by rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have pc : BitVec.add (n := 64) s.RIP 2#64 + BitVec.ofNat 64 8 = BitVec.add s.RIP 10#64 :=
    X86Proofs.add_ofNat_add s.RIP 2 8
  cases lam with
  | false =>
    have run := UserInstr.Prefix.moffsRun64 (c := rexContext s.DS 0x48) rfl fetch cpu
    rw [val,pc] at run
    exact run
  | true =>
    cases flag : (X86.Config.Feature_LAM_Moffs_Displacement : Bool) with
    | false =>
      have run := UserInstr.Prefix.moffsRun64Kept (c := rexContext s.DS 0x48) rfl fetch cpu flag
      rw [val,pc] at run
      exact run
    | true =>
      have run := UserInstr.Prefix.moffsRun64Canonical (c := rexContext s.DS 0x48)
        rfl fetch cpu flag canonical
      rw [pc] at run
      exact run

variable {live : Window.Present} {i : Fin 16}

theorem loadBus [inst : Bindings] (s : BusCpu) (A : AddressSpace) (lin : BitVec 64)
    (canonical : LAM_Canonicalize_Effective_Address (BitVec.ofNat 64 lin.toNat) = .ok lin) :
    letI := userFetchModel live i
    IRQ.Armed s → UserRun.SlotBacked s.external.ram i →
    s.DS.is_code.isSome → s.DS.is_64bit_mode_data_segment.isSome → s.DS.is_stack.isSome →
    @CodeIn Uart.Bus _ (userLayout live i) (codeRange s.RIP (0x48 :: 0xa1 :: immBytes 64 lin)) s →
    (∀ j < 8, Window.IsMapped live (lin.toNat + j)) →
    (∀ j < 8, A.vaToPa (lin + BitVec.ofNat 64 j) = some (slotByte i (lin.toNat + j))) →
    ∃ t, X86.Machine.step s = some (.next t) ∧ IRQ.Armed t ∧
      @Effect.Holds Uart.Bus _ (userLayout live i)
        (movRaxMoffs64Effect s.RIP 10 lin (viewOf A s)) s t := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro ready backed sc sm ss hc mapped cov
  let t := afterFetches (beforeFetch s) 11
  have fixed : fixedPart t = fixedPart s := by
    simp only [t,fixedPart,afterFetches,beforeFetch,resetStepFields]
  have model : Ready inst live i s := ready.model
  have ht : UserState.Hardware inst i t := model.hw.transfer fixed (Frame.refl _)
  have hi : lin.toNat + 8 ≤ 2^47 := by
    have h7 : lin.toNat + 7 < 2^32 + 2^26 := (mapped 7 (by decide)).2.1
    omega
  let seg := nullDataSegment s.DS
  have hs : UserAccess.SegmentOK seg lin lin := UserAccess.nullSegment _ sc sm ss lin
  have w : UserAccess.Width 64 := .inr (.inr (.inr (.inl rfl)))
  have lr : UserAccess.linearResult (UserAccess.logical t seg lin 64) lin .Normal_Alignment =
      .ok (UserAccess.linearize (UserAccess.logical t seg lin 64) lin) :=
    linear_normal _ _ (k := 8) rfl (endpoints_low hi (by decide))
  have read := logicalReadAny (A := A) ht model.window backed hs w .Normal_Alignment lr mapped cov
  have low := hc.below (by simp) (by simp)
  have hf := MemoryModel.modelReady_fetchReady (s := s) ready.model
  have bytes : BytesAt (beforeFetch s) (beforeFetch s).RIP (0x48 :: 0xa1 :: immBytes 64 lin) :=
    hc.bytesAt
  have fetch := memFetch_run_of_bytesAt_imm64 (beforeFetch s) 3 hf bytes low lin 2
    (immBytes_getElem?_append [0x48,0xa1] lin) (by simp) (by decide)
  have off := directOffset s lin canonical ht fetch
  have dec := IRQ.Library.X86Proofs.decodeLegacy0_run_of_A1_moffs s ready
    (rexContext s.DS 0x48) rfl _ 1 (by decide) rfl hc.bytesAt low
  rw [loadForm _ t _ _ rfl rfl rfl _ _ _ _ off read] at dec
  have mode : In64BitMode t := in64BitMode_of_flatCode64 ready.cpu.cs ready.cpu.efer.lma
  have step : X86.Machine.step s = some (.next (afterStep s 10 fun u =>
      writeResult (dataAccess u "load") (.reg 0 : Operand 64)
        (movSpec (memLoad (viewOf A s).external lin 64)) (BitVec.add s.RIP 10#64))) := by
    apply eq_of_finishDecoded (fun u : BusCpu => some (StepResult.next (finishStep u)))
    · exact ready.ready.repeatClear
    exact IRQ.Library.X86Proofs.step_rex_legacy0 s _ ready 0x48 0xa1 _
      (by unfold RexPrefix; decide) (legacyOpcode_of_check _ ⟨by decide,by decide⟩)
      hc.bytesAt low dec (mode.of_cs_lma_eq rfl rfl)
  refine ⟨_,step,armed_of_fixedPart ready (fixedPart_afterStep_load _ _ _ _ _) rfl,
    IRQ.Library.X86Proofs.afterStep_load_rip ready _ _ _ _,?_,trivial,
    AgreesExcept.afterStep_load s _ _ _ _⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep]
  exact Operand.read_writeResult_self _ _ _ _

end Moffs

variable {home : Window.Home} {live : Window.Present}

theorem moffsStep [guest : Bindings] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live}
    {known : Nat → Bool} (lin : BitVec 64)
    (canonical : LAM_Canonicalize_Effective_Address (BitVec.ofNat 64 lin.toNat) = .ok lin)
    (boot : Kernel.Spec.Guarantees.Booted pin w e b)
    (cov : CoveredPrefix e sig b (j+1))
    (user : User (traceWith e sig b) j p)
    (step : UserStep e sig (traceWith e sig b) p j)
    (event : (steppedWith e sig b j).cpu.Current_Event = .No_Event ∨
      (steppedWith e sig b j).cpu.Current_Event = .Interrupt_Event)
    (clear : ExecClear (traceWith e sig b j).cpu)
    (root : (traceWith e sig b j).cpu.CR3 = c6iMetalLayout.slotPml4 p)
    (mapped : WindowMapped live p (traceWith e sig b j).cpu.external)
    (ready : Harness.Spec.Controller.SlotReadyToStep s)
    (agree : Agree p known s (traceWith e sig b j))
    (code : CodeAt s (0x48 :: 0xa1 :: immBytes 64 lin))
    (pre : DataReadable s lin 8) (gstep : stepTo s t) :
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p known t (traceWith e sig b (j+1)) := by
  let x := steppedWith e sig b j
  obtain ⟨armedIn,h⟩ := armedAt (live := live) boot cov user event clear mapped
  have ax : Agree p known s x := agree.raise (sig j)
  have rb : RegAgree known s (input e x) := ax.regs.bus (e.uartStatus x.stepNum)
  have gready := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  obtain ⟨t',gst',-,ghold⟩ := mov_rax_moffs64_effect_step_data (σ := Virtual.Slot home live)
    s.RIP 0x48 (by decide) lin (fun u h => (show Virtual.Ok u from h.model).lam)
    s gready (codeIn_guest code) ⟨rfl,pre⟩
  have tt : t' = t := StepResult.next.inj (Option.some.inj (gst'.symm.trans gstep))
  subst tt
  have window : ∀ k < 8, Window.IsMapped live (lin.toNat + k) := pre.mem.1
  let A := slotSpace p live
  have trans : ∀ k < 8, A.vaToPa (lin + BitVec.ofNat 64 k) = some (slotByte p (lin.toNat + k)) :=
    slotSpan p (a := lin) window
  have backed := Kernel.Proofs.Direct.ProcessBoundary.backed boot (cov.mono (Nat.le_succ j)) user
  obtain ⟨u,bus,armedOut,hold⟩ := Moffs.loadBus (inst := bindAt e x) (live := live) (i := p)
    (input e x) A lin canonical armedIn
    (by
      intro q hq
      show (PhysicalMemory.read (raiseSignal (sig j) (traceWith e sig b j)).cpu.external q).isSome = true
      rw [raise_external]
      exact backed q hq)
    (by show x.cpu.DS.is_code.isSome = true; rw [h.segments.dsRole.code]; rfl)
    (by show x.cpu.DS.is_64bit_mode_data_segment.isSome = true; rw [h.segments.dsRole.data]; rfl)
    (by show x.cpu.DS.is_stack.isSome = true; rw [h.segments.dsRole.stack]; rfl)
    (by rw [← rb.rip]; exact codeIn_bus (st := e.uartStatus x.stepNum) ax code) window trans
  have word : memLoad s.external lin 64 =
      memLoad (Kernel.Proofs.Direct.UserStepBus.viewOf A (input e x)).external lin 64 := by
    apply memLoad_congr
    intro k hk
    have g := ax.bytes _ (window k hk)
    rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at g
    show PhysicalMemory.read s.external (lin + BitVec.ofNat 64 k) =
      (A.vaToPa (lin + BitVec.ofNat 64 k)).bind (fun pa => (input e x).external.ram[pa]?)
    rw [g,trans k hk]
    rfl
  have same : movRaxMoffs64Effect s.RIP 10 lin s = movRaxMoffs64Effect (input e x).RIP 10 lin
      (Kernel.Proofs.Direct.UserStepBus.viewOf A (input e x)) := by
    simp only [movRaxMoffs64Effect,Operand.read,rb.rip,word]
  rw [← same] at hold
  obtain ⟨simple,noMem⟩ := oneWrite (E := movRaxMoffs64Effect s.RIP 10 lin s)
    (d := 0) rfl (by decide)
  have out := stepOfBus bus armedOut hold ghold simple noMem boot cov user step root mapped agree
  have keep : after known (movRaxMoffs64Effect s.RIP 10 lin s) = known := by
    funext i
    simp only [after,movRaxMoffs64Effect,ite_self]
  rw [keep] at out
  exact out

end Harness.Proofs.ProcessSlotTransport
