import Harness.Proofs.ProcessSlotTransport
import Kernel.Proofs.ProcessSwitchClear

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine
open Kernel.Spec.Guarantees (TraceStates)
open Kernel.Spec.Execution Kernel.Spec.Platform Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.ProcessSwitch (FetchClear)
open Harness.Proofs.ProcessSlotTransport (ExecClear)

variable {x : PlatformState} {ip sp : BitVec 64} {s : TraceStates} {j l : Nat}

private theorem bitZero {f : BitVec 64} {i : Nat} (b : f.getLsbD i = false) :
    f.extractLsb' i 1 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j bound
  obtain rfl : j = 0 := by omega
  rw [BitVec.getLsbD_extractLsb',Nat.add_zero,b]
  rfl

private theorem maskedBit {f : BitVec 64} (mask : f &&& 0x3f7fd5 = 0)
    (i : Nat) (on : (0x3f7fd5 : BitVec 64).getLsbD i = true) : f.getLsbD i = false := by
  have eq := congrArg (fun v : BitVec 64 => v.getLsbD i) mask
  simp only [BitVec.getLsbD_and,on,Bool.and_true] at eq
  simpa using eq

theorem fresh_flags (h : Fresh x ip sp) :
    Prelude.RFLAGS.TrapFlagClear x.cpu.RFLAGS ∧ Prelude.RFLAGS.ResumeFlagClear x.cpu.RFLAGS :=
  ⟨⟨bitZero (maskedBit h.flags 8 rfl)⟩,⟨bitZero (maskedBit h.flags 16 rfl)⟩⟩

theorem returned_flags (h : Registers s j l) :
    Prelude.RFLAGS.TrapFlagClear (s l).cpu.RFLAGS ∧ Prelude.RFLAGS.ResumeFlagClear (s l).cpu.RFLAGS := by
  rw [h.flags]
  constructor
  · constructor
    apply bitZero
    rw [returnFlags,BitVec.getLsbD_or,BitVec.getLsbD_and,savedFlags,
      BitVec.getLsbD_or,BitVec.getLsbD_and]
    cases (Runtime.setSlice (s j).cpu.RFLAGS 16 1 0).getLsbD 8 <;> rfl
  · constructor
    apply bitZero
    rw [returnFlags,BitVec.getLsbD_or,BitVec.getLsbD_and]
    cases (savedFlags (s j).cpu.RFLAGS).getLsbD 16 <;> rfl

theorem fresh_clear (h : Fresh x ip sp) (fetch : FetchClear x) : ExecClear x.cpu where
  movss := fetch.1
  singleStep := fetch.2.1
  tf := (fresh_flags h).1
  rf := (fresh_flags h).2
  repeatClear := fetch.2.2

theorem returned_clear (h : Registers s j l) (fetch : FetchClear (s l)) :
    ExecClear (s l).cpu where
  movss := fetch.1
  singleStep := fetch.2.1
  tf := (returned_flags h).1
  rf := (returned_flags h).2
  repeatClear := fetch.2.2

end JobChannel.HTTPS.Agent.ProcessTools
