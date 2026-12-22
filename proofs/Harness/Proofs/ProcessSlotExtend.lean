import Harness.Proofs.ProcessSlotExtendTransport
import Harness.Proofs.ProcessSlotStore
import Kernel.Proofs.ExtendFormsBus
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movsx.Generated.RM8.Triple
import X86Proofs.Instructions.Movsxd.Generated.RM32.Triple

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open X86.UserProcess (codeRange)
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World
open Kernel.Proofs.Direct (input bindAt)
open Kernel.Proofs.Direct.UserStepBus (viewOf)
open Kernel.Proofs.Direct.UserStepBus.Extend (Decoder effect)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

private theorem simulate [guest : Bindings] {home : Window.Home} {live : Window.Present}
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    {m n len : Nat} {am : AddrMode} {dst : BitVec 5} {bytes : List UInt8}
    {extend : BitVec m → BitVec n} (span : SlotSpan)
    (decoder : Decoder bytes len am dst extend)
    (width : Kernel.Proofs.Direct.UserAccess.Width m) (size : n = 32 ∨ n = 64)
    (hd : dst.toNat < 16) (result : BitVec m → BitVec 64)
    (value : ∀ v, (extend v).setWidth 64 = result v)
    (guestRun : StepEffect (σ := Virtual.Slot home live)
      (DataLoadPre s.RIP (fun u => am.addr u (offsetBy s.RIP len)) (m/8))
      (codeRange s.RIP bytes)
      (fun u => effect s.RIP len dst
        (result (memLoad u.external (am.addr u (offsetBy s.RIP len)) m)))) :
    @ExtendStep home live guest w e sig b j p s t known am (m/8) len bytes := by
  intro boot cov user step event clear root mapped ready agree code pre gstep
  let x := steppedWith e sig b j
  obtain ⟨armedIn,h⟩ := armedAt (live := live) boot cov user event clear mapped
  have ax : Agree p known s x := agree.raise (sig j)
  have rb : RegAgree known s (input e x) := ax.regs.bus (e.uartStatus x.stepNum)
  have gready := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  obtain ⟨t',gst',-,ghold⟩ := guestRun s gready (codeIn_guest code) pre
  have tt : t' = t := by
    have := gst'.symm.trans gstep
    simp only [Option.some.injEq, X86.Machine.StepResult.next.injEq] at this
    exact this
  subst tt
  let lin := am.addr s (offsetBy s.RIP len)
  have liveBytes : ∀ k < m/8, Window.IsMapped live (lin.toNat + k) := pre.read.mem.1
  have linP : am.addrAt (input e x) len = lin := by
    show am.addr (input e x) (BitVec.add (input e x).RIP (BitVec.ofNat 64 len)) = lin
    rw [← rb.rip]
    exact (rb.addr am _).symm
  let A := slotSpace p live
  have trans := span p (a := lin) liveBytes
  have backed := Kernel.Proofs.Direct.ProcessBoundary.backed boot (cov.mono (Nat.le_succ j)) user
  obtain ⟨u,bus,armedOut,hold⟩ := Kernel.Proofs.Direct.UserStepBus.Extend.bus
    (inst := bindAt e x) (live := live) (i := p) (input e x) A decoder width size result value armedIn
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
    (by rw [linP]; exact liveBytes)
    (by rw [linP]; exact trans)
  have same : memLoad s.external lin m = memLoad (viewOf A (input e x)).external lin m := by
    apply memLoad_congr
    intro k hk
    have g := ax.bytes _ (liveBytes k hk)
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at g
    show PhysicalMemory.read s.external (lin + BitVec.ofNat 64 k) =
      ((slotSpace p live).vaToPa (lin + BitVec.ofNat 64 k)).bind
        (fun pa => (input e x).external.ram[pa]?)
    rw [g,trans k hk]
    rfl
  rw [linP, ← rb.rip, ← same] at hold
  have out := stepOfBus bus armedOut hold ghold
    (fun w hw => by
      simp only [effect, List.mem_singleton] at hw
      subst hw; exact ⟨rfl,hd⟩)
    (fun w hw => by
      simp only [effect, List.mem_singleton] at hw
      subst hw; rfl)
    boot cov user step root mapped agree
  exact ⟨out.1,out.2.1,out.2.2.1,out.2.2.2.1,
    Agree.mono (fun i hi => by unfold after; split <;> exact hi) out.2.2.2.2⟩

theorem extendStepsOfSpan (span : SlotSpan) : ExtendSteps := by
  constructor
  · intro home live guest w e sig b j p s t known reg am hv hx hb
    exact simulate (guest := guest) (s := s) span
      (Kernel.Proofs.Direct.UserStepBus.Extend.movzx_r32_m8 reg am hv hx hb)
      (by unfold Kernel.Proofs.Direct.UserAccess.Width; decide) (by decide)
      (gprNumber_zero_lt _ _) (fun v => v.setWidth 64)
      (fun _ => by unfold movzxSpec; exact BitVec.setWidth_setWidth (by decide))
      (movzx_r32_m8_effect_step_data s.RIP reg am hv hx hb)
  · intro home live guest w e sig b j p s t known rex hr reg am hv hx hb
    exact simulate (guest := guest) (s := s) span
      (Kernel.Proofs.Direct.UserStepBus.Extend.movzx_r32_m8_rex rex hr reg am hv hx hb)
      (by unfold Kernel.Proofs.Direct.UserAccess.Width; decide) (by decide)
      (gprNumber_zero_lt _ _) (fun v => v.setWidth 64)
      (fun _ => by unfold movzxSpec; exact BitVec.setWidth_setWidth (by decide))
      (movzx_r32_m8_rex_effect_step_data s.RIP rex hr reg am hv hx hb)
  · intro home live guest w e sig b j p s t known reg am hv hx hb
    exact simulate (guest := guest) (s := s) span
      (Kernel.Proofs.Direct.UserStepBus.Extend.movzx_r32_m16 reg am hv hx hb)
      (by unfold Kernel.Proofs.Direct.UserAccess.Width; decide) (by decide)
      (gprNumber_zero_lt _ _) (fun v => v.setWidth 64)
      (fun _ => by unfold movzxSpec; exact BitVec.setWidth_setWidth (by decide))
      (movzx_r32_m16_effect_step_data s.RIP reg am hv hx hb)
  · intro home live guest w e sig b j p s t known rex hr reg am hv hx hb
    exact simulate (guest := guest) (s := s) span
      (Kernel.Proofs.Direct.UserStepBus.Extend.movzx_r32_m16_rex rex hr reg am hv hx hb)
      (by unfold Kernel.Proofs.Direct.UserAccess.Width; decide) (by decide)
      (gprNumber_zero_lt _ _) (fun v => v.setWidth 64)
      (fun _ => by unfold movzxSpec; exact BitVec.setWidth_setWidth (by decide))
      (movzx_r32_m16_rex_effect_step_data s.RIP rex hr reg am hv hx hb)
  · intro home live guest w e sig b j p s t known reg am hv hx hb
    exact simulate (guest := guest) (s := s) span
      (Kernel.Proofs.Direct.UserStepBus.Extend.movsx_r32_m8 reg am hv hx hb)
      (by unfold Kernel.Proofs.Direct.UserAccess.Width; decide) (by decide)
      (gprNumber_zero_lt _ _) (fun v => (v.signExtend 32).setWidth 64)
      (fun _ => rfl)
      (movsx_r32_m8_effect_step_data s.RIP reg am hv hx hb)
  · intro home live guest w e sig b j p s t known rex hr reg am hv hx hb
    exact simulate (guest := guest) (s := s) span
      (Kernel.Proofs.Direct.UserStepBus.Extend.movsx_r32_m8_rex rex hr reg am hv hx hb)
      (by unfold Kernel.Proofs.Direct.UserAccess.Width; decide) (by decide)
      (gprNumber_zero_lt _ _) (fun v => (v.signExtend 32).setWidth 64)
      (fun _ => rfl)
      (movsx_r32_m8_rex_effect_step_data s.RIP rex hr reg am hv hx hb)
  · intro home live guest w e sig b j p s t known rex hr reg am hv hx hb
    exact simulate (guest := guest) (s := s) span
      (Kernel.Proofs.Direct.UserStepBus.Extend.movsxd_r64_m32 rex hr reg am hv hx hb)
      (by unfold Kernel.Proofs.Direct.UserAccess.Width; decide) (by decide)
      (gprNumber_zero_lt _ _) (fun v => v.signExtend 64)
      (fun _ => by simp only [movsxdSpec, BitVec.setWidth_eq])
      (movsxd_r64_m32_effect_step_data s.RIP rex hr reg am hv hx hb)

theorem extendSteps : ExtendSteps := extendStepsOfSpan slotSpan

theorem extendTransport : ExtendTransport := extendSteps.transport

end Harness.Proofs.ProcessSlotTransport
