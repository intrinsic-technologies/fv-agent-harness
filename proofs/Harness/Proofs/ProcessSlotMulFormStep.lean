import Harness.Proofs.ProcessSlotMulForm
import Harness.Proofs.ProcessSlotStoreSpec

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.World
open Kernel.Proofs.Direct (pin input bindAt)
open Kernel.Proofs.Direct.UserStepBus (ImulLoadImm viewOf)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

private theorem imulEffect {σ τ : Type} [PhysicalMemory σ] [PhysicalMemory τ]
    {s : X86.State σ} {u : X86.State τ} {known : Nat → Bool}
    (h : RegAgree known s u) (p : BitVec 64) (n : Nat) (dst : BitVec 5) (am : AddrMode)
    (imm : BitVec 32)
    (bytes : ∀ k < 8,
      PhysicalMemory.read s.external (am.addr s (p + BitVec.ofNat 64 n) + BitVec.ofNat 64 k) =
      PhysicalMemory.read u.external (am.addr s (p + BitVec.ofNat 64 n) + BitVec.ofNat 64 k)) :
    imulR64M64Imm32Effect p n dst am imm s = imulR64M64Imm32Effect p n dst am imm u := by
  have load := memLoad_congr (n := 64) bytes
  simp only [imulR64M64Imm32Effect, Operand.read]
  rw [load, h.addr am _]

theorem imulLoadImmStepOf (slotSpan : SlotSpan) (busRule : ImulLoadImm) : ImulLoadImmStep := by
  intro home live guest w e sig b j p s t known rex hrex reg am hv hrx hrb imm boot cov user
    step event clear root mapped ready agree code pre gstep
  let x := steppedWith e sig b j
  obtain ⟨armedIn,h⟩ := armedAt (live := live) boot cov user event clear mapped
  have ax : Agree p known s x := agree.raise (sig j)
  have rb : RegAgree known s (input e x) := ax.regs.bus (e.uartStatus x.stepNum)
  have gready := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  obtain ⟨t',gst',-,ghold⟩ := imul_r64_m64_imm32_effect_step_data (σ := Virtual.Slot home live) s.RIP rex
    hrex reg am hv hrx hrb imm s gready (codeIn_guest code) pre
  have tt : t' = t := by
    have := gst'.symm.trans gstep
    simp only [Option.some.injEq, X86.Machine.StepResult.next.injEq] at this
    exact this
  subst tt
  let lin := am.addr s (offsetBy s.RIP (7 + am.tail.length))
  have span := pre.read.mem.1
  have live8 : ∀ k < 8, Window.IsMapped live (lin.toNat + k) := span
  have linP : am.addrAt (input e x) (7 + am.tail.length) = lin := by
    show am.addr (input e x) (BitVec.add (input e x).RIP (BitVec.ofNat 64 (7 + am.tail.length))) = lin
    rw [← rb.rip]
    exact (rb.addr am _).symm
  let A := slotSpace p live
  have trans := slotSpan p (a := lin) live8
  have backed := Kernel.Proofs.Direct.ProcessBoundary.backed boot (cov.mono (Nat.le_succ j)) user
  obtain ⟨u,bus,armedOut,hold⟩ := busRule
    (inst := bindAt e x) (live := live) (i := p) (input e x) A rex hrex reg am hv hrx hrb imm armedIn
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
  have same : imulR64M64Imm32Effect s.RIP (7 + am.tail.length)
      (gprNumber 0 (rexR rex.toBitVec) reg) am imm s =
      imulR64M64Imm32Effect (input e x).RIP (7 + am.tail.length)
        (gprNumber 0 (rexR rex.toBitVec) reg) am imm (viewOf A (input e x)) := by
    rw [← rb.rip]
    apply imulEffect (known := known) (u := viewOf A (input e x))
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
      simp only [imulR64M64Imm32Effect, List.mem_singleton] at hw
      subst hw; exact ⟨rfl,gprNumber_zero_lt _ _⟩)
    (fun w hw => by
      simp only [imulR64M64Imm32Effect, List.mem_singleton] at hw
      subst hw; rfl)
    boot cov user step root mapped agree

end Harness.Proofs.ProcessSlotTransport
