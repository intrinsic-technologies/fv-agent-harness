import Harness.Proofs.ProcessSlotMov
import Kernel.Proofs.UserStepBusRule
import Kernel.Proofs.UserStepBusMovLoadAny
import Harness.Proofs.ProcessSlotLoad

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open X86.UserProcess (codeRange)
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin input bindAt)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

variable {home : Window.Home} {live : Window.Present}

theorem gprNumber_zero_lt (hi3 : BitVec 1) (low : BitVec 3) :
    (gprNumber 0 hi3 low).toNat < 16 := by
  have h3 : hi3.toNat < 2 := hi3.isLt
  have hl : low.toNat < 8 := low.isLt
  simp only [gprNumber, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have z : (0 : BitVec 1).toNat = 0 := rfl
  rw [z]
  omega

theorem armedAt {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat} {p : Fin 16}
    (boot : Kernel.Spec.Guarantees.Booted pin w e b)
    (cov : CoveredPrefix e sig b (j+1))
    (user : User (traceWith e sig b) j p)
    (event : (steppedWith e sig b j).cpu.Current_Event = .No_Event ∨
      (steppedWith e sig b j).cpu.Current_Event = .Interrupt_Event)
    (clear : ExecClear (traceWith e sig b j).cpu)
    (mapped : WindowMapped live p (traceWith e sig b j).cpu.external) :
    (letI : Bindings := bindAt e (steppedWith e sig b j);
      letI := Kernel.Proofs.Direct.UserStepBus.userFetchModel live p;
      Kernel.Proofs.Direct.IRQ.Armed (input e (steppedWith e sig b j))) ∧
    Kernel.Proofs.Direct.UserRun.Ready p (steppedWith e sig b j) := by
  let x := steppedWith e sig b j
  have hx : x = raiseSignal (sig j) (traceWith e sig b j) := rfl
  have h := Kernel.Proofs.Direct.ProcessBoundary.steppedReady boot (cov.mono (Nat.le_succ j)) user
  have he := boot.2.1
  have ctl := Kernel.Proofs.Direct.ProcessBoundary.controls h he
  have cx : ExecClear x.cpu := clear.raise (sig j)
  have mx : WindowMapped live p x.cpu.external := by
    rw [hx, raise_external]; exact mapped
  have allowed : Kernel.Proofs.Direct.IRQ.Allowed (input e x) := by
    refine ⟨cx.singleStep,h.task,h.breakpt,h.busLock,?_⟩
    rcases event with ev | ev
    · exact .inl ev
    · exact .inr (.inl ⟨ev,h.masked⟩)
  have quiet : Kernel.Proofs.Direct.IRQ.Quiet (input e x) :=
    ⟨allowed,h.slot.user.active,h.sti,cx.movss,cx.singleStep,h.task,h.breakpt,h.busLock,
      cx.tf,cx.rf,cx.repeatClear,h.msr⟩
  have codeOK : Kernel.Proofs.Direct.UserInstr.CodeOK (input e x) (input e x) := by
    refine ⟨rfl,h.roles.flat,h.roles.nonstack,?_,?_⟩
    · show x.cpu.CS.is_code.isSome = true
      rw [h.roles.code]; rfl
    · show x.cpu.CS.is_64bit_mode_data_segment.isSome = true
      rw [h.roles.data]; rfl
  exact ⟨Kernel.Proofs.Direct.UserStepBus.armed (inst := bindAt e x) (live := live)
    (i := p) ctl.cpu quiet ctl.features ⟨h.slot.hardware he,codeOK,fun v hv => ⟨true,mx v hv⟩⟩,h⟩

theorem stepOfBus [Bindings] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live}
    {known : Nat → Bool} {E : Effect} {u : Kernel.Proofs.Direct.BusCpu}
    (bus : Kernel.Proofs.Direct.BusStep e (steppedWith e sig b j) u)
    (armedOut : letI : Bindings := bindAt e (steppedWith e sig b j)
      letI := Kernel.Proofs.Direct.UserStepBus.userFetchModel live p
      Kernel.Proofs.Direct.IRQ.Armed u)
    (hold : @Effect.Holds _ _ (Kernel.Proofs.Direct.UserStepBus.userLayout live p) E
      (input e (steppedWith e sig b j)) u)
    (ghold : @Effect.Holds _ _ (Virtual.layout home live) E s t)
    (simple : ∀ w ∈ E.writes, SimpleWrite w)
    (noMem : ∀ w ∈ E.writes, w.component.isMem = false)
    (boot : Kernel.Spec.Guarantees.Booted pin w e b)
    (cov : CoveredPrefix e sig b (j+1))
    (user : User (traceWith e sig b) j p)
    (step : UserStep e sig (traceWith e sig b) p j)
    (root : (traceWith e sig b j).cpu.CR3 = c6iMetalLayout.slotPml4 p)
    (mapped : WindowMapped live p (traceWith e sig b j).cpu.external)
    (agree : Agree p known s (traceWith e sig b j)) :
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p (after known E) t (traceWith e sig b (j+1)) := by
  let x := steppedWith e sig b j
  have hx : x = raiseSignal (sig j) (traceWith e sig b j) := rfl
  have ax : Agree p known s x := agree.raise (sig j)
  have mx : WindowMapped live p x.cpu.external := by
    rw [hx, raise_external]; exact mapped
  obtain ⟨next,slot⟩ := next_of_bus step bus
  have fixed := by
    letI : MemoryLayout Uart.Bus := Kernel.Proofs.Direct.UserStepBus.userLayout live p
    exact user_of_fixed (u := input e x) (c := x.cpu) rfl next hold.agrees.rest
  have r : x.cpu.CR3 = (traceWith e sig b j).cpu.CR3 := by rw [hx, raise_CR3]
  have hcpl : x.cpu.CPL = (traceWith e sig b j).cpu.CPL := by rw [hx, raise_CPL]
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · rw [fixed.1, hcpl]; exact user.1
  · show c6iMetalLayout.activeSlotOfCR3 (traceWith e sig b (j+1)).cpu.CR3 = some p
    rw [fixed.2, r]
    exact user.2
  · obtain ⟨-,q,-,-⟩ := armedOut
    rw [← next]
    exact ⟨q.movss,q.singleStep,q.tf,q.rf,q.repeatClear⟩
  · rw [fixed.2, r, root]
  · intro v hv
    exact (Kernel.Proofs.Direct.ProcessBoundary.byteAddress boot cov user p v true _).mpr
      (mapped v hv)
  · exact Agree.next simple noMem (st := e.uartStatus x.stepNum) ax mx ghold hold next slot

theorem loadStep [guest : Bindings] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live}
    {known : Nat → Bool} {homeP : Window.Home}
    (baseP : ∀ v, Window.IsMapped live v → Window.base homeP v = slotByte p v)
    (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (hv : am.Valid) (hrx : rexX rex.toBitVec = am.rexX) (hrb : rexB rex.toBitVec = am.rexB)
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
    (code : CodeAt s (rex :: 0x8B :: am.modrm reg :: am.tail))
    (pre : DataLoadPre s.RIP (fun s' => am.addr s' (offsetBy s.RIP (movLoadLen am))) 8 s)
    (gstep : stepTo s t) :
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p (after known (movR64M64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am s)) t
      (traceWith e sig b (j+1)) := by
  let x := steppedWith e sig b j
  have hx : x = raiseSignal (sig j) (traceWith e sig b j) := rfl
  obtain ⟨armedIn,h⟩ := armedAt (live := live) boot cov user event clear mapped
  have ax : Agree p known s x := agree.raise (sig j)
  have rb : RegAgree known s (input e x) := ax.regs.bus (e.uartStatus x.stepNum)
  have gready := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  obtain ⟨t',gst',-,ghold⟩ := mov_r64_m64_effect_step_data (σ := Virtual.Slot home live) s.RIP rex
    hrex reg am hv hrx hrb s gready (codeIn_guest code) pre
  have tt : t' = t := by
    have := gst'.symm.trans gstep
    simp only [Option.some.injEq, X86.Machine.StepResult.next.injEq] at this
    exact this
  subst tt
  let lin := am.addr s (offsetBy s.RIP (movLoadLen am))
  have span := pre.read.mem.1
  have live8 : ∀ k < 8, Window.IsMapped live (lin.toNat + k) := span
  have linP : am.addrAt (input e x) (3 + am.tail.length) = lin := by
    show am.addr (input e x) (BitVec.add (input e x).RIP (BitVec.ofNat 64 (3 + am.tail.length))) = lin
    rw [← rb.rip]
    exact (rb.addr am _).symm
  let A := Window.view homeP live
  have trans : ∀ k < 8, A.vaToPa (lin + BitVec.ofNat 64 k) = some (slotByte p (lin.toNat + k)) := by
    intro k hk
    have m := live8 k hk
    have small : lin.toNat + k < 2^64 := by
      have := m.2.1
      unfold Window.startVA Window.extent at this
      omega
    have tn : (lin + BitVec.ofNat 64 k).toNat = lin.toNat + k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : k < 2^64 := by omega
      rw [Nat.mod_eq_of_lt this]
      exact Nat.mod_eq_of_lt small
    have m' : Window.IsMapped live (lin + BitVec.ofNat 64 k).toNat := by rw [tn]; exact m
    show (if Window.IsMapped live (lin + BitVec.ofNat 64 k).toNat then
      some (RingThree.word homeP.data ((lin + BitVec.ofNat 64 k).toNat - Window.startVA)) else none) = _
    rw [ite_eq_left m', tn, ← baseP _ m]
    rfl
  have backed := Kernel.Proofs.Direct.ProcessBoundary.backed boot (cov.mono (Nat.le_succ j)) user
  obtain ⟨u,bus,armedOut,hold⟩ := Kernel.Proofs.Direct.UserStepBus.mov_r64_m64_any
    (inst := bindAt e x) (live := live) (i := p) (input e x) A rex hrex reg am hv hrx hrb armedIn
    (by
      intro q hq
      show (PhysicalMemory.read (raiseSignal (sig j) (traceWith e sig b j)).cpu.external q).isSome = true
      rw [raise_external]
      exact backed q hq)
    (by split
        · exact h.ssCode
        · show x.cpu.DS.is_code.isSome = true
          rw [h.segments.dsRole.code]; rfl)
    (by split
        · exact h.ssData
        · show x.cpu.DS.is_64bit_mode_data_segment.isSome = true
          rw [h.segments.dsRole.data]; rfl)
    (by split
        · show x.cpu.SS.is_stack.isSome = true
          rw [h.roles.stack]; rfl
        · show x.cpu.DS.is_stack.isSome = true
          rw [h.segments.dsRole.stack]; rfl)
    (by rw [← rb.rip]; exact codeIn_bus (st := e.uartStatus x.stepNum) ax code)
    (by rw [linP]; exact live8)
    (by rw [linP]; exact trans)
  have same : movR64M64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am s =
      movR64M64Effect (input e x).RIP (gprNumber 0 (rexR rex.toBitVec) reg) am
        (Kernel.Proofs.Direct.UserStepBus.viewOf A (input e x)) := by
    rw [← rb.rip]
    apply RegAgree.movLoad (u := Kernel.Proofs.Direct.UserStepBus.viewOf A (input e x))
      ⟨rb.rip,rb.gpr,rb.flags,rb.xmm,rb.mxcsr⟩
    intro k hk
    have m := live8 k hk
    have g := ax.bytes _ m
    have small : lin.toNat + k < 2^64 := by
      have := m.2.1
      unfold Window.startVA Window.extent at this
      omega
    have ofn : BitVec.ofNat 64 (lin.toNat + k) = lin + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt small]
    rw [ofn] at g
    show PhysicalMemory.read s.external (lin + BitVec.ofNat 64 k) =
      (A.vaToPa (lin + BitVec.ofNat 64 k)).bind (fun pa => (input e x).external.ram[pa]?)
    rw [g, trans k hk]
    rfl
  rw [← same] at hold
  exact stepOfBus bus armedOut hold ghold
    (fun w hw => by
      simp only [movR64M64Effect, List.mem_singleton] at hw
      subst hw; exact ⟨rfl,gprNumber_zero_lt _ _⟩)
    (fun w hw => by
      simp only [movR64M64Effect, List.mem_singleton] at hw
      subst hw; rfl)
    boot cov user step root mapped agree

end Harness.Proofs.ProcessSlotTransport
