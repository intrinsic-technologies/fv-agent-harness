import Harness.Proofs.ProcessSlotLoadForms
import Harness.Proofs.ProcessSlotStoreSpec
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open X86.UserProcess (codeRange)
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin input bindAt pin_eq_pinned)
open Kernel.Proofs.Direct.UserStepBus (LoadForm loadFormEffect viewOf LoadBusForms)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

variable {home : Window.Home} {live : Window.Present}
  {bytes : List UInt8} {am : AddrMode} {len n : Nat}
  {dst : BitVec 5} {update : BitVec n → BitVec 64 → BitVec 64}

private theorem guestLoadForm [Bindings] (ip : BitVec 64)
    (form : LoadForm bytes am len n dst update) :
    StepEffect (σ := Virtual.Slot home live)
      (DataLoadPre ip (fun u => am.addr u (offsetBy ip len)) (n / 8))
      (codeRange ip bytes) (loadFormEffect ip am len n dst update) := by
  intro s h code pre
  cases form with
  | r32Low reg am hv hx hb =>
    exact mov_r32_m32_low_effect_step_data ip reg am hv hx hb s h code pre
  | r8Rex rex hr reg am hv hx hb =>
    have run := mov_r8_m8_rex_effect_step_data ip rex hr reg am hv hx hb s h code pre
    simp only [movR8M8Effect, Operand.read_reg64] at run
    exact run
  | r32Rex rex hr reg am hv hx hb =>
    exact mov_r32_m32_effect_step_data ip rex hr reg am hv hx hb s h code pre
  | r8 reg am hv hx hb =>
    have run := mov_r8_m8_norex_effect_step_data ip reg am hv hx hb s h code pre
    simp only [movR8M8NoRexEffect, Operand.read_reg64] at run
    exact run
  | r16 reg am hv hx hb =>
    have run := mov_r16_m16_effect_step_data ip reg am hv hx hb s h code pre
    simp only [movR16M16Effect, Operand.read_reg64] at run
    exact run
  | r16Rex rex hr reg am hv hx hb =>
    have run := mov_r16_m16_rex_effect_step_data ip rex hr reg am hv hx hb s h code pre
    simp only [movR16M16Effect, Operand.read_reg64] at run
    exact run

private theorem loadRegBound (form : LoadForm bytes am len n dst update) : dst.toNat < 16 := by
  cases form with
  | r8 => simp only [byteRegGpr, BitVec.toNat_setWidth]; omega
  | _ => exact gprNumber_zero_lt _ _

private theorem loadSame {σ τ : Type} [PhysicalMemory σ] [PhysicalMemory τ]
    {s : X86.State σ} {u : X86.State τ} {known : Nat → Bool}
    (form : LoadForm bytes am len n dst update) (h : RegAgree known s u)
    (same : ∀ k < n / 8,
      PhysicalMemory.read s.external (am.addr s (offsetBy s.RIP len) + BitVec.ofNat 64 k) =
      PhysicalMemory.read u.external (am.addr s (offsetBy s.RIP len) + BitVec.ofNat 64 k)) :
    loadFormEffect s.RIP am len n dst update s =
      loadFormEffect u.RIP am len n dst update u := by
  have g : s.GPR[gprIndex dst] = u.GPR[gprIndex dst] := h.gpr ⟨dst.toNat,loadRegBound form⟩
  have ml := memLoad_congr (n := n) same
  unfold offsetBy at ml
  simp only [loadFormEffect, ← h.rip, g]
  rw [ml, h.addr]

theorem loadFormsOfSpan (span : SlotSpan) (busForms : LoadBusForms) : LoadForms := by
  intro home live guest w e sig b j p s t known bytes am len n dst update form
    boot cov user step event clear root mapped ready agree code pre gstep
  let x := steppedWith e sig b j
  obtain ⟨armedIn,h⟩ := armedAt (live := live) boot cov user event clear mapped
  have ax : Agree p known s x := agree.raise (sig j)
  have rb : RegAgree known s (input e x) := ax.regs.bus (e.uartStatus x.stepNum)
  have gready := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  obtain ⟨t',gst',-,ghold⟩ := guestLoadForm (home := home) (live := live) s.RIP form s gready
    (codeIn_guest code) pre
  have tt : t' = t := by
    have := gst'.symm.trans gstep
    simp only [Option.some.injEq, X86.Machine.StepResult.next.injEq] at this
    exact this
  subst tt
  let lin := am.addr s (offsetBy s.RIP len)
  have window : ∀ k < n / 8, Window.IsMapped live (lin.toNat + k) := pre.read.mem.1
  have linP : am.addrAt (input e x) len = lin := by
    show am.addr (input e x) (BitVec.add (input e x).RIP (BitVec.ofNat 64 len)) = lin
    rw [← rb.rip]
    exact (rb.addr am _).symm
  let A := slotSpace p live
  have trans : ∀ k < n / 8, A.vaToPa (lin + BitVec.ofNat 64 k) = some (slotByte p (lin.toNat + k)) :=
    span p (a := lin) window
  have backed := Kernel.Proofs.Direct.ProcessBoundary.backed boot (cov.mono (Nat.le_succ j)) user
  obtain ⟨u,bus,armedOut,hold⟩ := busForms
    (inst := bindAt e x) (live := live) (i := p) (input e x) A form armedIn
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
    (by rw [linP]; exact window)
    (by rw [linP]; exact trans)
  have same : loadFormEffect s.RIP am len n dst update s =
      loadFormEffect (input e x).RIP am len n dst update (viewOf A (input e x)) := by
    apply loadSame (u := viewOf A (input e x)) (known := known) form
      ⟨rb.rip,rb.gpr,rb.flags,rb.xmm,rb.mxcsr⟩
    intro k hk
    have g := ax.bytes _ (window k hk)
    have ofn : BitVec.ofNat 64 (lin.toNat + k) = lin + BitVec.ofNat 64 k := by
      simp only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [ofn] at g
    show PhysicalMemory.read s.external (lin + BitVec.ofNat 64 k) =
      (A.vaToPa (lin + BitVec.ofNat 64 k)).bind (fun pa => (input e x).external.ram[pa]?)
    rw [g, trans k hk]
    rfl
  rw [← same] at hold
  have out := stepOfBus bus armedOut hold ghold
    (fun w hw => by
      simp only [loadFormEffect, List.mem_singleton] at hw
      subst hw; exact ⟨rfl,loadRegBound form⟩)
    (fun w hw => by
      simp only [loadFormEffect, List.mem_singleton] at hw
      subst hw; rfl)
    boot cov user step root mapped agree
  have keep : after known (loadFormEffect s.RIP am len n dst update s) = known := by
    funext i
    simp only [after, loadFormEffect, ite_self]
  rw [keep] at out
  exact out

theorem loadTransportOfSteps (loads : LoadForms) : LoadTransport := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear root mapped ready agree form code gstep _
  obtain ⟨am,len,n,dst,update,enc,pre,hk⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by rw [pin_eq_pinned]; exact hb
  rw [hk]
  exact loads (guest := guest) (sig := sig) (j := j) (p := p) (s := s) (t := t) enc
    boot cov user step event clear root mapped ready agree code pre gstep

end Harness.Proofs.ProcessSlotTransport
