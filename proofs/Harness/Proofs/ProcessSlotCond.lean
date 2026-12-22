import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotCore
import Harness.Proofs.ProcessSlotForm
import Kernel.Proofs.UserStepBusCond
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open X86.UserProcess (codeRange)
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Proofs.Direct (pin input bindAt BusCpu)
open Kernel.Proofs.Direct.UserStepBus (ArmedEffect userFetchModel)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

private theorem condReg {σ τ : Type} [PhysicalMemory σ] [PhysicalMemory τ]
    {s : X86.State σ} {u : X86.State τ} {known : Nat → Bool}
    (h : RegAgree known s u) {n : Nat} (hi : BitVec 1) (lo : BitVec 3) :
    (Operand.reg (n := n) (gprNumber 0 hi lo)).read s =
      (Operand.reg (n := n) (gprNumber 0 hi lo)).read u := by
  have g := h.gpr ⟨_, gprNumber_zero_lt hi lo⟩
  unfold Operand.read
  simp only [gprIndex, Fin.getElem_fin]
  rw [g]

private def condPre {σ : Type} (ip : BitVec 64) (cc : BitVec 4) (c : Bool)
    (s : X86.State σ) : Prop :=
  s.RIP = ip ∧ condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = c

private theorem condEffects [Bindings] {home : Window.Home} {live : Window.Present}
    {s : Virtual.Cpu home live} {u : BusCpu} {known : Nat → Bool}
    {cc : BitVec 4} {bytes : List UInt8} (form : CondCode cc bytes)
    (rb : RegAgree known s u) (p : Fin 16) (e : PlatformEnv) (x : PlatformState) (c : Bool) :
    ∃ (g : Virtual.Cpu home live → Effect) (b : BusCpu → Effect),
      StepEffect (condPre s.RIP cc c) (codeRange s.RIP bytes) g ∧
      (letI : Bindings := bindAt e x
       letI := userFetchModel live p
       ArmedEffect (condPre s.RIP cc c) (codeRange s.RIP bytes) b) ∧
      g s = b u ∧ (b u).flags = none ∧
      ∃ (d : BitVec 5) (v : BitVec 64), d.toNat < 16 ∧
        (b u).writes = [⟨(Operand.reg d : Operand 64), v⟩] := by
  cases form with
  | set8 m reg low =>
    refine ⟨_, _, setcc_r8_effect_step s.RIP cc m reg low c,
      (letI : Bindings := bindAt e x
       letI := userFetchModel live p
       Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.setcc_r8_effect_step s.RIP cc m reg low c),
      ?_, rfl, _, _, gprNumber_zero_lt _ _, rfl⟩
    simp only [setccR8Effect, condReg rb]
  | set8Rex r m rex reg =>
    refine ⟨_, _, setcc_r8_rex_effect_step s.RIP cc r rex m reg c,
      (letI : Bindings := bindAt e x
       letI := userFetchModel live p
       Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.setcc_r8_rex_effect_step s.RIP cc r rex m reg c),
      ?_, rfl, _, _, gprNumber_zero_lt _ _, rfl⟩
    simp only [setccR8Effect, condReg rb]
  | cmov32 m reg =>
    refine ⟨_, _, cmov_r32_r32_effect_step s.RIP cc m reg c,
      (letI : Bindings := bindAt e x
       letI := userFetchModel live p
       Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.cmov_r32_r32_effect_step s.RIP cc m reg c),
      ?_, rfl, _, _, gprNumber_zero_lt _ _, rfl⟩
    simp only [cmovR32R32Effect, condReg rb]
  | cmov32Rex r m rex reg =>
    refine ⟨_, _, cmov_r32_r32_rex_effect_step s.RIP cc r rex m reg c,
      (letI : Bindings := bindAt e x
       letI := userFetchModel live p
       Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.cmov_r32_r32_rex_effect_step s.RIP cc r rex m reg c),
      ?_, rfl, _, _, gprNumber_zero_lt _ _, rfl⟩
    simp only [cmovR32R32Effect, condReg rb]
  | cmov64 r m rex reg =>
    refine ⟨_, _, cmov_r64_r64_effect_step s.RIP cc r rex m reg c,
      (letI : Bindings := bindAt e x
       letI := userFetchModel live p
       Kernel.Proofs.Direct.UserStepBus.Lib.X86Proofs.cmov_r64_r64_effect_step s.RIP cc r rex m reg c),
      ?_, rfl, _, _, gprNumber_zero_lt _ _, rfl⟩
    simp only [cmovR64R64Effect, condReg rb]

theorem condStep : CondStep := by
  intro guest w e sig b j p home live s t known bytes cc form reads boot cov user step event
    clear mapped ready agree code gstep
  let x := steppedWith e sig b j
  have rb : RegAgree known s (input e x) := (agree.raise (sig j)).regs.bus _
  let c := condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)
  obtain ⟨g, bRun, guestRun, physRun, same, flags, d, v, hd, writes⟩ :=
    condEffects (home := home) (live := live) (s := s) (u := input e x) form rb p e x c
  have simple : ∀ w ∈ (bRun (input e x)).writes, SimpleWrite w := by
    rw [writes]
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨rfl,hd⟩
  have noMem : ∀ w ∈ (bRun (input e x)).writes, w.component.isMem = false := by
    rw [writes]
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    rfl
  have gpre : condPre s.RIP cc c s := ⟨rfl,rfl⟩
  have ppre : condPre s.RIP cc c (input e x) := ⟨rb.rip.symm,(reads.same rb).symm⟩
  have out := formStep (guest := guest) (home := home) (live := live)
    (s := s) (t := t) (bytes := bytes) (known := known)
    (w := w) (e := e) (sig := sig) (b := b) (j := j) (p := p)
    (preG := condPre s.RIP cc c) (preP := condPre s.RIP cc c) (effG := g) (effP := bRun)
    guestRun physRun gpre ppre same simple noMem
    boot cov user step event clear mapped ready agree code gstep
  have kept : after known (bRun (input e x)) = known := by
    funext i
    simp only [after, flags, ite_self]
  rw [kept] at out
  exact out

theorem condTransport : CondTransport := by
  intro guest w e sig b j p home live hb
  dsimp only
  intro s t bytes known next cov user step event _ clear _ mapped ready agree form code gstep _
  obtain ⟨cc,enc,reads,rfl⟩ := form
  have boot : Kernel.Spec.Guarantees.Booted pin w e b := by
    rw [Kernel.Proofs.Direct.pin_eq_pinned]
    exact hb
  exact condStep (guest := guest) (sig := sig) (j := j) (p := p) (s := s) (t := t)
    cc enc reads boot cov user step event clear mapped ready agree code gstep

end Harness.Proofs.ProcessSlotTransport
