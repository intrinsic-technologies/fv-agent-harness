import Harness.Proofs.FamilyChoice
import Harness.Proofs.ProcessSlotMulFormReg
import Kernel.Proofs.MulFormRegBus

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open X86.UserProcess (codeRange)
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.World
open Kernel.Proofs.Direct (pin input bindAt)
open Kernel.Proofs.Direct.UserStepBus (MulRegInput mulRegRun mulRegArmed userFetchModel)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

section Inputs
variable {σ τ : Type} [PhysicalMemory σ] [PhysicalMemory τ] {known : Nat → Bool}
  {s : X86.State σ} {u : X86.State τ} {bytes : List UInt8} {E : Effect}

private theorem mulRead (h : RegAgree known s u) (n : Nat) (r : BitVec 5) (hr : r.toNat < 16) :
    (Operand.reg r : Operand n).read s = (Operand.reg r : Operand n).read u := by
  have g := h.gpr ⟨r.toNat,hr⟩
  simp only [Operand.read, gprIndex, Fin.getElem_fin]
  rw [g]

private theorem mulInput (h : RegAgree known s u) (form : MulRegInput s bytes E) :
    MulRegInput u bytes E := by
  have reg := mulRead h
  cases form with
  | mulR64 rex modrm hr hm hg =>
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, mulR64Effect, reg]
      using MulRegInput.mulR64 (s := u) rex modrm hr hm hg
  | mulR32 modrm hm hg =>
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, mulR32Effect, reg]
      using MulRegInput.mulR32 (s := u) modrm hm hg
  | mulR32Rex rex modrm hr hm hg =>
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, mulR32Effect, reg]
      using MulRegInput.mulR32Rex (s := u) rex modrm hr hm hg
  | imulR64 rex modrm hr hm hg =>
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, imulR64Effect, reg]
      using MulRegInput.imulR64 (s := u) rex modrm hr hm hg
  | imulR32 modrm hm hg =>
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, imulR32Effect, reg]
      using MulRegInput.imulR32 (s := u) modrm hm hg
  | imulR32Rex rex modrm hr hm hg =>
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, imulR32Effect, reg]
      using MulRegInput.imulR32Rex (s := u) rex modrm hr hm hg
  | divR64 rex modrm hr hm hg hd =>
    simp (disch := first | apply gprNumber_zero_lt | decide) only [reg] at hd
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, divR64Effect, reg]
      using MulRegInput.divR64 (s := u) rex modrm hr hm hg hd
  | divR32 modrm hm hg hd =>
    simp (disch := first | apply gprNumber_zero_lt | decide) only [reg] at hd
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, divR32Effect, reg]
      using MulRegInput.divR32 (s := u) modrm hm hg hd
  | divR32Rex rex modrm hr hm hg hd =>
    simp (disch := first | apply gprNumber_zero_lt | decide) only [reg] at hd
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, divR32Effect, reg]
      using MulRegInput.divR32Rex (s := u) rex modrm hr hm hg hd
  | idivR64 rex modrm hr hm hg hd =>
    simp (disch := first | apply gprNumber_zero_lt | decide) only [reg] at hd
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, idivR64Effect, reg]
      using MulRegInput.idivR64 (s := u) rex modrm hr hm hg hd
  | idivR32 modrm hm hg hd =>
    simp (disch := first | apply gprNumber_zero_lt | decide) only [reg] at hd
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, idivR32Effect, reg]
      using MulRegInput.idivR32 (s := u) modrm hm hg hd
  | idivR32Rex rex modrm hr hm hg hd =>
    simp (disch := first | apply gprNumber_zero_lt | decide) only [reg] at hd
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, idivR32Effect, reg]
      using MulRegInput.idivR32Rex (s := u) rex modrm hr hm hg hd
  | imulR64R64 rex hr modrm hm =>
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, imulR64R64Effect, reg]
      using MulRegInput.imulR64R64 (s := u) rex hr modrm hm
  | imulR32R32 modrm hm =>
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, imulR32R32Effect, reg]
      using MulRegInput.imulR32R32 (s := u) modrm hm
  | imulR32R32Rex rex hr modrm hm =>
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, imulR32R32Effect, reg]
      using MulRegInput.imulR32R32Rex (s := u) rex hr modrm hm
  | imulR64R64Imm8 rex hr modrm hm imm =>
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, imulR64R64Imm8Effect, reg]
      using MulRegInput.imulR64R64Imm8 (s := u) rex hr modrm hm imm
  | imulR32R32Imm8 modrm hm imm =>
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, imulR32R32Imm8Effect, reg]
      using MulRegInput.imulR32R32Imm8 (s := u) modrm hm imm
  | imulR32R32Imm8Rex rex hr modrm hm imm =>
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, imulR32R32Imm8Effect, reg]
      using MulRegInput.imulR32R32Imm8Rex (s := u) rex hr modrm hm imm
  | imulR64R64Imm32 rex hr modrm hm imm =>
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, imulR64R64Imm32Effect, reg]
      using MulRegInput.imulR64R64Imm32 (s := u) rex hr modrm hm imm
  | imulR32R32Imm32 modrm hm imm =>
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, imulR32R32Imm32Effect, reg]
      using MulRegInput.imulR32R32Imm32 (s := u) modrm hm imm
  | imulR32R32Imm32Rex rex hr modrm hm imm =>
    simpa (disch := first | apply gprNumber_zero_lt | decide) only [h.rip, imulR32R32Imm32Effect, reg]
      using MulRegInput.imulR32R32Imm32Rex (s := u) rex hr modrm hm imm

private theorem mulWrites (form : MulRegInput s bytes E) (w : Write) (hw : w ∈ E.writes) :
    SimpleWrite w ∧ w.component.isMem = false := by
  cases form <;>
    simp only [mulR64Effect, mulR32Effect, imulR64Effect, imulR32Effect,
      divR64Effect, divR32Effect, idivR64Effect, idivR32Effect, imulR64R64Effect, imulR32R32Effect,
      imulR64R64Imm8Effect, imulR32R32Imm8Effect, imulR64R64Imm32Effect, imulR32R32Imm32Effect,
      List.mem_cons, List.not_mem_nil, or_false] at hw
  all_goals
    first
    | rcases hw with rfl | rfl <;> exact ⟨⟨rfl,by decide⟩,rfl⟩
    | subst w; exact ⟨⟨rfl,gprNumber_zero_lt _ _⟩,rfl⟩

end Inputs

theorem mulRegStep : MulRegStep := by
  intro home live guest w e sig b j p s t known bytes E form boot cov user step event clear mapped
    ready agree code gstep
  let x := steppedWith e sig b j
  have ax : Agree p known s x := agree.raise (sig j)
  have rb : RegAgree known s (input e x) := ax.regs.bus (e.uartStatus x.stepNum)
  obtain ⟨armedIn,h⟩ := armedAt (live := live) boot cov user event clear mapped
  have root : (traceWith e sig b j).cpu.CR3 = c6iMetalLayout.slotPml4 p := by
    rw [← raise_CR3 (sig j)]
    exact (h.slot.hardware boot.2.1).root
  obtain ⟨u,bus,armedOut,hold⟩ := by
    letI : Bindings := bindAt e x
    letI := userFetchModel live p
    exact mulRegArmed (mulInput rb form) armedIn (by
      rw [← rb.rip]
      exact codeIn_bus (st := e.uartStatus x.stepNum) ax code)
  have gready := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  obtain ⟨t',gst',-,ghold⟩ := mulRegRun form gready (codeIn_guest code)
  have tt : t' = t := by
    have := gst'.symm.trans gstep
    simp only [Option.some.injEq, X86.Machine.StepResult.next.injEq] at this
    exact this
  subst tt
  exact stepOfBus bus armedOut hold ghold
    (fun w hw => (mulWrites form w hw).1) (fun w hw => (mulWrites form w hw).2)
    boot cov user step root mapped agree

theorem mulR64Step : MulR64Step := by
  intro home live guest w e sig b j p s t known rex modrm hr hm hg
  exact mulRegStep (guest := guest) (s := s) (t := t) (known := known)
    (w := w) (e := e) (sig := sig) (b := b) (j := j) (p := p) (.mulR64 rex modrm hr hm hg)

theorem mulRegTransportOfPin (pinned : pin = Harness.Spec.Runtime.large) : MulRegTransport := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear _ mapped ready agree form code gstep _
  obtain ⟨E,enc,rfl⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by rw [pinned]; exact hb
  exact mulRegStep (guest := guest) (sig := sig) (j := j) (p := p) (s := s) (t := t) enc
    boot cov user step event clear mapped ready agree code gstep

end Harness.Proofs.ProcessSlotTransport
