import Kernel.Proofs.PrepMsrMove
import Kernel.Proofs.PrepJoinRestore

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs.Direct.PrepMsr
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.GrubBoot PrepJoin

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def beforeFx (cpu : Cpu) : X86.State Unit :=
  {initialized c6iMetalLayout with
    MXCSR := cpu.MXCSR
    FP87 := cpu.FP87
    FP87_Control := cpu.FP87_Control
    FP87_Status := cpu.FP87_Status
    FP87_Tag_Word := cpu.FP87_Tag_Word
    FP87_FIP := cpu.FP87_FIP
    FP87_FDP := cpu.FP87_FDP
    FP87_FOP := cpu.FP87_FOP
    FP87_FCS := cpu.FP87_FCS
    FP87_FDS := cpu.FP87_FDS
    ZMM := xmmPart cpu.ZMM}

def beforeMsr (cpu : Cpu) : X86.State Unit :=
  {beforeFx cpu with
    IA32_STAR := cpu.IA32_STAR
    IA32_LSTAR := cpu.IA32_LSTAR
    IA32_FMASK := cpu.IA32_FMASK}

structure Canonical (z : X86.State Unit) : Prop where
  reset : beforeFetch z = z
  returned : afterReturn z = z
  fs : z.FS = mkNullSeg true
  gs : z.GS = mkNullSeg true

omit [Kernel.Proofs.NetworkConfig] in
theorem startCanonical {cpu : Cpu} : Canonical (beforeMsr cpu) := ⟨rfl,rfl,rfl,rfl⟩

namespace Control

variable {pc : Addr} {n : Nat} {guard : Registers → Prop} {put : Cpu → Cpu}
variable {s : GrubBoot.State} {z : X86.State Unit}

def update (put : Cpu → Cpu) (z : X86.State Unit) : X86.State Unit :=
  {put {z with external := {}} with external := ()}

omit [Kernel.Proofs.NetworkConfig] in
theorem stable (site : Control pc n guard put) (a : Option AsyncSignal)
    (h : stablePart s.cpu = z) (hz : Canonical z) :
    stablePart (out put n a s).cpu = update put z := by
  let x := raiseCpuSignal a s.cpu
  have r : stablePart (finishStep (prepared x n)) = z :=
    record_state (x := x) (len := n) (use := .pure) (f := fun _ => false)
      (raised_state h a) rfl hz.reset
  have eq (t : Cpu) : stablePart (put t) = update put (stablePart t) := by
    cases site with
    | debug => rfl
    | msr m => cases m <;> rfl
  exact (eq _).trans (congrArg (update put) r)

omit [Kernel.Proofs.NetworkConfig] in
theorem vector (site : Control pc n guard put) (a : Option AsyncSignal)
    (h : VectorBound s.cpu) : VectorBound (out put n a s).cpu := by
  cases site with
  | debug => exact h.raise a
  | msr m => cases m <;> exact h.raise a

omit [Kernel.Proofs.NetworkConfig] in
theorem canonical (site : Control pc n guard put) (hz : Canonical z) :
    Canonical (update put z) := by
  have reset : beforeFetch (update put z) = update put (beforeFetch z) := by
    cases site with
    | debug => rfl
    | msr m => cases m <;> rfl
  have returned : afterReturn (update put z) = update put (afterReturn z) := by
    cases site with
    | debug => rfl
    | msr m => cases m <;> rfl
  refine ⟨reset.trans (congrArg (update put) hz.reset),
    returned.trans (congrArg (update put) hz.returned),?_,?_⟩
  · cases site with
    | debug => exact hz.fs
    | msr m => cases m <;> exact hz.fs
  · cases site with
    | debug => exact hz.gs
    | msr m => cases m <;> exact hz.gs

end Control

end Kernel.Proofs.Direct.PrepMsr
