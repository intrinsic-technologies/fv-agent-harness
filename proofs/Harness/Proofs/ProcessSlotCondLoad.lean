import Harness.Proofs.ProcessSlotCondAccess
import Harness.Proofs.ProcessSlotStore
import Kernel.Proofs.UserStepBusCondLoad

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open X86.UserProcess (codeRange)
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Proofs.Direct (pin input bindAt BusCpu)
open Kernel.Proofs.Direct.UserStepBus (condLoad condLoadEffect userFetchModel userLayout viewOf)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

variable {home : Window.Home} {live : Window.Present}

private theorem loadPair [Bindings] {cc : BitVec 4} {bytes : List UInt8}
    {am : AddrMode} {len count : Nat} {p : Fin 16} {x : BusCpu}
    (span : SlotSpan) (form : CondLoadCode cc bytes am len count)
    (ip : BitVec 64) (c : Bool) (e : PlatformEnv) (b : PlatformState)
    (armed : letI : Bindings := bindAt e b
      letI := userFetchModel live p
      Kernel.Proofs.Direct.IRQ.Armed x)
    (data : CondAccess live p x am bytes)
    (here : ∀ k < count, Window.IsMapped live ((am.addrAt x len).toNat + k)) :
    ∃ (n : Nat) (d : BitVec 5), n / 8 = count ∧ d.toNat < 16 ∧
      StepEffect (σ := Virtual.Slot home live)
        (fun s => DataLoadPre ip (fun u => am.addr u (offsetBy ip len)) count s ∧
          condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = c)
        (codeRange ip bytes) (condLoadEffect ip len n d am c) ∧
      (letI : Bindings := bindAt e b
       letI := userFetchModel live p
       ∃ u, X86.Machine.step x = some (.next u) ∧ Kernel.Proofs.Direct.IRQ.Armed u ∧
         @Effect.Holds Uart.Bus _ (userLayout live p)
           (condLoadEffect x.RIP len n d am (condHolds cc (StatusFlags.ofRFLAGS x.RFLAGS))
             (viewOf (slotSpace p live) x)) x u) := by
  have trans := span (a := am.addrAt x len) p here
  cases form with
  | cmov32 reg am hv hx hb =>
    refine ⟨32, gprNumber 0 0 reg, rfl, gprNumber_zero_lt _ _, ?_, ?_⟩
    · exact cmov_r32_m32_effect_step_data ip cc reg am hv hx hb c
    · exact condLoad (inst := bindAt e b) (live := live) (i := p) x (slotSpace p live)
        [] (by simp) (by simp) 32 (.inr rfl) rfl rfl rfl rfl (fun _ => rfl)
        cc reg am hv (AddrContext.legacy _ am hx hb).toSeg armed data.backed data.sc
        data.sm data.ss data.code here trans
  | cmov32Rex r hr reg am hv hx hb =>
    refine ⟨32, gprNumber 0 (rexR r.toBitVec) reg, rfl, gprNumber_zero_lt _ _, ?_, ?_⟩
    · exact cmov_r32_m32_rex_effect_step_data ip cc r hr reg am hv hx hb c
    · have h := hr.rexPrefix
      have out := condLoad (inst := bindAt e b) (live := live) (i := p) x (slotSpace p live)
        [r] (by simpa using h.scanPrefix) (by simp) 32 (.inr rfl)
        (by rw [scanContext_rex _ _ h]; exact hr.operand_size x.DS)
        (by rw [scanContext_rex _ _ h]; rfl) (by rw [scanContext_rex _ _ h]; rfl)
        (by rw [scanContext_rex _ _ h]; rfl) (by rw [scanContext_rex _ _ h]; intro; rfl)
        cc reg am hv (by rw [scanContext_rex _ _ h]; exact (AddrContext.rex _ _ am hx hb).toSeg)
        armed data.backed data.sc data.sm data.ss data.code here trans
      simp only [scanContext_rex _ _ h] at out
      exact out
  | cmov64 r hr reg am hv hx hb =>
    refine ⟨64, gprNumber 0 (rexR r.toBitVec) reg, rfl, gprNumber_zero_lt _ _, ?_, ?_⟩
    · have eq : condLoadEffect (σ := Virtual.Slot home live) ip (4 + am.tail.length) 64
          (gprNumber 0 (rexR r.toBitVec) reg) am c =
          cmovR64M64Effect ip (4 + am.tail.length) (gprNumber 0 (rexR r.toBitVec) reg) am c := by
        funext s
        simp only [condLoadEffect, cmovR64M64Effect, cmovSpec, BitVec.setWidth_eq]
      rw [eq]
      exact cmov_r64_m64_effect_step_data ip cc r hr reg am hv hx hb c
    · have h := hr.rexPrefix
      have out := condLoad (inst := bindAt e b) (live := live) (i := p) x (slotSpace p live)
        [r] (by simpa using h.scanPrefix) (by simp) 64 (.inl rfl)
        (by rw [scanContext_rex _ _ h]; exact hr.operand_size x.DS)
        (by rw [scanContext_rex _ _ h]; rfl) (by rw [scanContext_rex _ _ h]; rfl)
        (by rw [scanContext_rex _ _ h]; rfl) (by rw [scanContext_rex _ _ h]; intro; rfl)
        cc reg am hv (by rw [scanContext_rex _ _ h]; exact (AddrContext.rex _ _ am hx hb).toSeg)
        armed data.backed data.sc data.sm data.ss data.code here trans
      simp only [scanContext_rex _ _ h] at out
      exact out

private theorem loadSame {p : Fin 16} {known : Nat → Bool} {s : Virtual.Cpu home live}
    {x : PlatformState} {cc : BitVec 4} {d : BitVec 5} {n len : Nat} {am : AddrMode}
    (span : SlotSpan) (ax : Agree p known s x) (st : UInt8) (reads : KnownCondition known cc)
    (hd : d.toNat < 16) (here : ∀ k < n / 8,
      Window.IsMapped live ((am.addr s (offsetBy s.RIP len)).toNat + k)) :
    let y := busOf x.cpu st
    condLoadEffect s.RIP len n d am (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)) s =
      condLoadEffect y.RIP len n d am (condHolds cc (StatusFlags.ofRFLAGS y.RFLAGS))
        (viewOf (slotSpace p live) y) := by
  intro y
  let lin := am.addr s (offsetBy s.RIP len)
  let z := viewOf (slotSpace p live) y
  have rb := ax.regs.bus st
  have rz : RegAgree known s z := ⟨rb.rip,rb.gpr,rb.flags,rb.xmm,rb.mxcsr⟩
  have trans := span (a := lin) p here
  have load : memLoad s.external lin n = memLoad z.external lin n := by
    apply memLoad_congr
    intro k hk
    have m : Window.IsMapped live (lin.toNat + k) := here k hk
    have g := ax.bytes _ m
    have small : lin.toNat + k < 2^64 := by
      have := m.2.1
      unfold Window.startVA Window.extent at this
      omega
    have ofn : BitVec.ofNat 64 (lin.toNat + k) = lin + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt small]
    change PhysicalMemory.read s.external (BitVec.ofNat 64 (lin.toNat + k)) = _ at g
    rw [ofn] at g
    show PhysicalMemory.read s.external (lin + BitVec.ofNat 64 k) =
      ((slotSpace p live).vaToPa (lin + BitVec.ofNat 64 k)).bind (fun pa => y.external.ram[pa]?)
    rw [g, trans k hk]
    rfl
  have gr := rz.gpr ⟨d.toNat,hd⟩
  change condLoadEffect s.RIP len n d am (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)) s =
    condLoadEffect z.RIP len n d am (condHolds cc (StatusFlags.ofRFLAGS z.RFLAGS)) z
  rw [← rz.rip, ← reads.same rz]
  unfold condLoadEffect
  simp only [Operand.read, gprIndex, Fin.getElem_fin]
  simp only [lin, offsetBy] at load
  rw [← rz.addr am _, gr, load]

theorem condLoadStepOf (span : SlotSpan) : CondLoadStep := by
  intro guest w e sig b j p home live s t known bytes am len count cc form reads boot cov user
    step event clear root mapped ready agree code pre gstep
  let x := steppedWith e sig b j
  let y := input e x
  have ax : Agree p known s x := agree.raise (sig j)
  have rb : RegAgree known s y := ax.regs.bus _
  let c := condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)
  have here : ∀ k < count, Window.IsMapped live
      ((am.addr s (offsetBy s.RIP len)).toNat + k) := pre.read.mem.1
  obtain ⟨armed,data⟩ := condAccess am boot cov user event clear mapped agree code
  obtain ⟨n,d,hn,hd,run,u,bus,armedOut,hold⟩ := loadPair (home := home)
    (live := live) (p := p) (x := y) span form s.RIP c e x armed data
    (by rw [rb.condAddr]; exact here)
  have gready := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  obtain ⟨t',gst',-,ghold⟩ := run s gready (codeIn_guest code) ⟨pre,rfl⟩
  have tt : t' = t := by
    have := gst'.symm.trans gstep
    simp only [Option.some.injEq, X86.Machine.StepResult.next.injEq] at this
    exact this
  rw [tt] at ghold
  have same : condLoadEffect s.RIP len n d am c s =
      condLoadEffect y.RIP len n d am (condHolds cc (StatusFlags.ofRFLAGS y.RFLAGS))
        (viewOf (slotSpace p live) y) :=
    loadSame (n := n) (len := len) (am := am) span ax (e.uartStatus x.stepNum) reads hd
      (by rw [hn]; exact here)
  rw [← same] at hold
  have out := stepOfBus (home := home) (live := live) (s := s) (t := t) (known := known)
    (w := w) (e := e) (sig := sig) (b := b) (j := j) (p := p) (u := u)
    (E := condLoadEffect s.RIP len n d am c s) bus armedOut hold ghold
    (fun w hw => by
      simp only [condLoadEffect, List.mem_singleton] at hw
      subst hw; exact ⟨rfl,hd⟩)
    (fun w hw => by
      simp only [condLoadEffect, List.mem_singleton] at hw
      subst hw; rfl)
    boot cov user step root mapped agree
  exact ⟨out.1,out.2.1,out.2.2.1,out.2.2.2.1,
    Agree.mono (fun i hi => by unfold after; split <;> exact hi) out.2.2.2.2⟩

theorem condLoadTransportOf (run : CondLoadStep) : CondLoadTransport := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear root mapped ready agree form code gstep _
  obtain ⟨cc,am,len,count,enc,reads,pre,rfl⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by
    rw [Kernel.Proofs.Direct.pin_eq_pinned]
    exact hb
  exact run (guest := guest) (sig := sig) (j := j) (p := p) (s := s) (t := t)
    cc enc reads boot cov user step event clear root mapped ready agree code pre gstep

theorem condLoadStep : CondLoadStep :=
  condLoadStepOf slotSpan

theorem condLoadTransport : CondLoadTransport :=
  condLoadTransportOf condLoadStep

end Harness.Proofs.ProcessSlotTransport
