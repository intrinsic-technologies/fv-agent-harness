import Kernel.Proofs.PrepQuietReject
import Kernel.Proofs.PrepCertBoundary
import Kernel.Proofs.PrepJoinFixed
import Kernel.Proofs.PrepJoinStage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepQuiet

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

structure Ready (w : InitialWorld) (e : PlatformEnv) (l : Loader) (h : Hardware)
    (m : Ram) (s : GrubBoot.State) : Prop where
  safe : PrepPlan.Safe w l m s
  boundary : PrepCert.Boundary e h s.cpu
  context : PrepNmi.Context false s.cpu
  fixed : PrepJoin.Fixed s.cpu
  upper : ∀ i : Fin 32, 16 ≤ i.val → s.cpu.GPR[i] = 0
  bank : Bank s.cpu.external
  df : DirectionFlagClear s.cpu.RFLAGS
  flags : clearDirectionFlag (clearStatusFlags s.cpu.RFLAGS) = 2

structure Passed (w : InitialWorld) (e : PlatformEnv) (l : Loader) (h : Hardware)
    (m : Ram) (s t : GrubBoot.State) : Prop where
  ready : Ready w e l h m t
  ip : t.cpu.RIP = 0x200355
  rsp : t.cpu.GPR[4] = 0x1240000
  rax : t.cpu.GPR[0] = bump (w.payload 3).size
  pci : t.pci = s.pci
  frame : Frame (fun p => ¬ PrepNmi.Scratch false p) s.cpu.external t.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {l : Loader} {h : Hardware}
variable {m : Ram} {s t : GrubBoot.State} {x : View}

theorem Passed.of_matches (start : Ready w e l h m s) (safe : PrepPlan.Safe w l m t)
    (boundary : PrepCert.Boundary e h t.cpu) (ctx : PrepNmi.Context false t.cpu)
    (fixed : PrepJoin.Fixed t.cpu)
    (kept : ∀ i : Fin 32, 16 ≤ i.val → t.cpu.GPR[i] = s.cpu.GPR[i])
    (df : dfBit t.cpu.RFLAGS = dfBit s.cpu.RFLAGS)
    (flags : clearDirectionFlag (clearStatusFlags t.cpu.RFLAGS) =
      clearDirectionFlag (clearStatusFlags s.cpu.RFLAGS))
    (pci : t.pci = s.pci)
    (result : Cursor s.cpu.external (bump (w.payload 3).size) 0x200355 0x1240000 x)
    (actual : PrepCert.Matches x (PrepCert.project t.cpu)) :
    Passed w e l h m s t := by
  have frame : Frame (fun p => ¬ PrepNmi.Scratch false p) s.cpu.external t.cpu.external := by
    rw [← result.ram]
    exact actual.mem
  have regs : t.cpu.GPR = x.regs := actual.regs
  refine ⟨⟨safe,boundary,ctx,fixed,fun i hi => (kept i hi).trans (start.upper i hi),
    bank_after start.bank ctx frame,df.trans start.df,flags.trans start.flags⟩,actual.pc.trans result.ip,?_,?_,pci,frame⟩
  · rw [regs]
    exact result.rsp
  · rw [regs]
    exact result.result

theorem Halted.of_matches (reset : PrepPlan.Reset s) (unsupported : ¬ h.Supported)
    (pci : t.pci = s.pci) (result : Halted s.cpu.external x)
    (actual : PrepCert.Matches x (PrepCert.project t.cpu)) :
    PrepPlan.Outcome w e l h m t ∧ ¬ h.Supported ∧
      LoaderSpan.Zeroed t.cpu.external bootScratch := by
  have halt : t.cpu.RIP = 0x2074a0 := actual.pc.trans result.pc
  exact ⟨(rejected (w := w) (e := e) (l := l) (m := m) reset unsupported pci halt).1,
    unsupported,zero_after result.zero actual.mem⟩

end Kernel.Proofs.Direct.PrepQuiet
