import Harness.Proofs.ProcessSlotMiscSpec
import Harness.Proofs.ProcessSlotCore
import Harness.Proofs.ProcessSlotForm
import Kernel.Proofs.UserStepBusMisc
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86Proofs
open X86.UserProcess (codeRange)
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Proofs.Direct (pin input bindAt)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

private theorem miscIndex (g : Fin 16) : (BitVec.ofNat 5 g.val).toNat = g.val := by
  simp only [BitVec.toNat_ofNat]
  omega

private theorem statusBit {a b : BitVec 64}
    (h : StatusFlags.ofRFLAGS a = StatusFlags.ofRFLAGS b)
    {i : Nat} (bit : i ∈ flagBits) (ne : i ≠ 10) : a.getLsbD i = b.getLsbD i := by
  simp only [flagBits, List.mem_cons, List.mem_nil_iff, or_false] at bit
  rcases bit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact congrArg StatusFlags.CF h
  · exact congrArg StatusFlags.PF h
  · exact congrArg StatusFlags.AF h
  · exact congrArg StatusFlags.ZF h
  · exact congrArg StatusFlags.SF h
  · exact absurd rfl ne
  · exact congrArg StatusFlags.OF h

private theorem cldRegs {σ τ : Type} [PhysicalMemory σ] [MemoryLayout σ]
    [PhysicalMemory τ] [MemoryLayout τ] {s t : X86.State σ} {u v : X86.State τ}
    {known : Nat → Bool} {a : BitVec 64} (pre : RegAgree known s u)
    (g : (cldEffect a 1 s).Holds s t) (b : (cldEffect a 1 u).Holds u v) :
    RegAgree known t v where
  rip := g.rip.trans b.rip.symm
  gpr := by
    intro i
    have gs := g.agrees.agree (.reg (BitVec.ofNat 5 i.val)) (by simp) rfl
    have bs := b.agrees.agree (.reg (BitVec.ofNat 5 i.val)) (by simp) rfl
    simp only [Component.Agrees, gprIndex, Fin.getElem_fin, miscIndex] at gs bs
    rw [gs,bs]
    exact pre.gpr i
  flags := by
    intro i track
    by_cases df : i = 10
    · subst i
      have cleared : dfBit t.RFLAGS = dfBit v.RFLAGS :=
        Eq.trans (show dfBit t.RFLAGS = 0 from g.writes)
          (show dfBit v.RFLAGS = 0 from b.writes).symm
      simpa [dfBit] using congrArg (fun z : BitVec 1 => z.getLsbD 0) cleared
    · have gs : StatusFlags.ofRFLAGS t.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS :=
        g.agrees.agree .flags (by simp) rfl
      have bs : StatusFlags.ofRFLAGS v.RFLAGS = StatusFlags.ofRFLAGS u.RFLAGS :=
        b.agrees.agree .flags (by simp) rfl
      rw [statusBit gs track.1 df,statusBit bs track.1 df]
      exact pre.flags i track
  xmm := by
    intro i
    have gs := g.agrees.agree (.xmm (BitVec.ofNat 5 i.val)) (by simp) rfl
    have bs := b.agrees.agree (.xmm (BitVec.ofNat 5 i.val)) (by simp) rfl
    simp only [Component.Agrees, xmmIndex, Fin.getElem_fin, miscIndex] at gs bs
    rw [gs,bs]
    exact pre.xmm i
  mxcsr := by
    have gs : t.MXCSR = s.MXCSR := g.agrees.agree .mxcsr (by simp) rfl
    have bs : v.MXCSR = u.MXCSR := b.agrees.agree .mxcsr (by simp) rfl
    rw [gs,bs]
    exact pre.mxcsr

theorem cldStep : CldStep := by
  intro home live guest w e sig b j p s t known boot cov user step event clear mapped
    ready agree code gstep
  let x := steppedWith e sig b j
  have hx : x = raiseSignal (sig j) (traceWith e sig b j) := rfl
  have ax : Agree p known s x := agree.raise (sig j)
  have rb : RegAgree known s (input e x) := ax.regs.bus (e.uartStatus x.stepNum)
  obtain ⟨armedIn,h⟩ := armedAt (live := live) boot cov user event clear mapped
  have hc := codeIn_bus (st := e.uartStatus x.stepNum) ax code
  obtain ⟨u,bus,armedOut,hold⟩ := Kernel.Proofs.Direct.UserStepBus.busStep_of_armedEffect
    (e := e) (b := x) (live := live) (i := p) (pre := fun v => v.RIP = s.RIP)
    (code := codeRange s.RIP [0xfc]) (eff := cldEffect s.RIP 1)
    (by
      letI : Bindings := bindAt e x
      letI := Kernel.Proofs.Direct.UserStepBus.userFetchModel live p
      exact Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.cld_effect_step s.RIP)
    armedIn hc rb.rip.symm
  have gr := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  obtain ⟨t',gst',-,ghold⟩ := cld_effect_step s.RIP s gr (codeIn_guest code) rfl
  have tt : t' = t := by
    have := gst'.symm.trans gstep
    simp only [Option.some.injEq, X86.Machine.StepResult.next.injEq] at this
    exact this
  subst t'
  have mem : t.external = s.external :=
    cld_effect_exact s.RIP s gr (codeIn_guest code) rfl t gst'
  obtain ⟨next,slot⟩ := next_of_bus step bus
  letI : MemoryLayout Uart.Bus := Kernel.Proofs.Direct.UserStepBus.userLayout live p
  have fixed := user_of_fixed (u := input e x) (c := x.cpu) rfl next hold.agrees.rest
  have hroot : x.cpu.CR3 = c6iMetalLayout.slotPml4 p := (h.slot.hardware boot.2.1).root
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · rw [fixed.1,hx,raise_CPL]
    exact user.1
  · show c6iMetalLayout.activeSlotOfCR3 (traceWith e sig b (j+1)).cpu.CR3 = some p
    rw [fixed.2,hx,raise_CR3]
    exact user.2
  · obtain ⟨-,q,-,-⟩ := armedOut
    rw [← next]
    exact ⟨q.movss,q.singleStep,q.tf,q.rf,q.repeatClear⟩
  · exact fixed.2.trans hroot
  · intro v hv
    exact (Kernel.Proofs.Direct.ProcessBoundary.byteAddress boot cov user p v true _).mpr
      (mapped v hv)
  · refine ⟨(cldRegs rb ghold hold).unbus next,?_⟩
    intro v hv
    have hb := cells_kept (e := cldEffect s.RIP 1 (input e x)) (by
      intro w hw
      simp only [cldEffect, List.mem_singleton] at hw
      subst hw
      rfl) hold (slotByte p v)
    change PhysicalMemory.read u.external.ram (slotByte p v) =
      PhysicalMemory.read x.cpu.external (slotByte p v) at hb
    rw [mem,slot _ (userByteAddress_in_slot (mapped v hv)),hb]
    exact ax.bytes v hv

open X86.Helpers in
private def NopRules (bytes : List UInt8) (len : Nat) : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings] [Translate_Linear_To_Physical.Semantics σ]
    [Handle_Vectored_Event.Semantics σ] [MemoryModel σ] (a : BitVec 64),
    StepEffect (σ := σ) (fun s => s.RIP = a) (codeRange a bytes) (fun _ => nopEffect a len) ∧
    Kernel.Proofs.Direct.UserStepBus.ArmedEffect (σ := σ) (fun s => s.RIP = a)
      (codeRange a bytes) (fun _ => nopEffect a len)

private theorem nopSteps {bytes : List UInt8} (len : Nat)
    (rules : NopRules bytes len) : MiscStep bytes := by
  intro home live guest w e sig b j p s t known boot cov user step event clear mapped
    ready agree code gstep
  let x := steppedWith e sig b j
  have rb : RegAgree known s (input e x) := (agree.raise (sig j)).regs.bus (e.uartStatus x.stepNum)
  have r := formStep (guest := guest) (home := home) (live := live) (bytes := bytes)
    (preG := fun v => v.RIP = s.RIP) (preP := fun v => v.RIP = s.RIP)
    (effG := fun _ => nopEffect s.RIP len) (effP := fun _ => nopEffect s.RIP len)
    (rules (σ := Virtual.Slot home live) s.RIP).1
    (by
      letI : Bindings := bindAt e x
      letI := Kernel.Proofs.Direct.UserStepBus.userFetchModel live p
      exact (rules (σ := Uart.Bus) s.RIP).2)
    rfl rb.rip.symm rfl (by simp [nopEffect]) (by simp [nopEffect])
    boot cov user step event clear mapped ready agree code gstep
  have same : after known (nopEffect s.RIP len) = known := by
    funext i
    simp only [after, nopEffect, ite_self]
  rw [same] at r
  exact r

theorem miscSteps : MiscSteps := by
  intro bytes enc
  cases enc with
  | cld => exact cldStep
  | nop =>
    refine nopSteps 1 ?_
    intro σ mem inst tr ev model a
    exact ⟨nop_effect_step a, Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.nop_effect_step a⟩
  | nop66 =>
    refine nopSteps 2 ?_
    intro σ mem inst tr ev model a
    exact ⟨nop_66_effect_step a, Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.nop_66_effect_step a⟩
  | nopR modrm hm hr =>
    refine nopSteps 3 ?_
    intro σ mem inst tr ev model a
    exact ⟨nop_r_effect_step a modrm hm hr,
      Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.nop_r_effect_step a modrm hm hr⟩
  | nopM pre hp hl am hv hb hx =>
    refine nopSteps (nopMemLen pre am) ?_
    intro σ mem inst tr ev model a
    exact ⟨nop_m_effect_step a pre hp hl am hv hb hx,
      Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.nop_m_effect_step a pre hp hl am hv hb hx⟩

theorem miscTransport : MiscTransport := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear _ mapped ready agree form code gstep _
  obtain ⟨enc,le⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by
    rw [Kernel.Proofs.Direct.pin_eq_pinned]
    exact hb
  obtain ⟨user',clear',root',mapped',agree'⟩ :=
    @miscSteps bytes enc home live guest w e sig b j p s t known
      boot cov user step event clear mapped ready agree code gstep
  exact ⟨user',clear',root',mapped',agree'.mono le⟩

end Harness.Proofs.ProcessSlotTransport
