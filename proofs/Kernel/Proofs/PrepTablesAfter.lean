import Kernel.Proofs.PrepTablesReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepTables

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.GrubBoot
open PrepJoin
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure AtBoundary (early : Bool) (w : InitialWorld) (l : Loader) (orig : Ram)
    (e : PlatformEnv) (hw : Hardware) (z : X86.State Unit) (s : GrubBoot.State) : Prop where
  boundary : PrepCert.Boundary e hw s.cpu
  ctx : PrepNmi.Context early s.cpu
  safe : PrepPlan.Safe w l orig s
  stable : stablePart s.cpu = z
  fetch : beforeFetch z = z
  returned : afterReturn z = z
  vector : VectorBound s.cpu
  pci : s.pci = {}
  upper : ∀ i : Fin 32, 16 ≤ i.val → s.cpu.GPR[i] = 0
  bank : Backed s.cpu.external ⟨0x100000,0x3ff00000⟩
  df : DirectionFlagClear s.cpu.RFLAGS
  flags : clearDirectionFlag (clearStatusFlags s.cpu.RFLAGS) = 2

abbrev Permanent := AtBoundary false

variable {w : InitialWorld} {l : Loader} {orig : Ram} {e : PlatformEnv} {hw : Hardware}
variable {z : X86.State Unit} {s u : GrubBoot.State}

omit [Kernel.Proofs.NetworkConfig] in
theorem Op.active (op : Op) (ip : s.cpu.RIP = op.pc) : terminal s = false := by
  unfold terminal
  rw [ip]
  cases op <;> rfl

theorem Op.advance (op : Op) (he : EnvValid c6iMetalLayout e)
    (start : stablePart s.cpu = z) (ip : s.cpu.RIP = op.pc)
    (guard : op.Guard s.cpu) (sw : op.Switch s.cpu)
    (h : AtBoundary true w l orig e hw z u)
    (same : Early.Matches (PrepCert.project s.cpu) (PrepCert.project u.cpu))
    (a : Option AsyncSignal) (clear : (raiseCpuSignal a u.cpu).Current_Event ≠ .NMI_Event) :
    let t := op.next u a
    PrepPlan.Move e hw a u t ∧
      AtBoundary op.early w l orig e hw (op.update z) t ∧
      t.cpu.RIP = op.dest ∧ t.cpu.GPR = s.cpu.GPR ∧
      Frame (fun p => ¬ PrepNmi.Scratch true p) (op.memory s.cpu.external) t.cpu.external ∧
      t.cpu.RFLAGS = s.cpu.RFLAGS := by
  obtain ⟨g,ready⟩ := op.replay (h.stable.trans start.symm) same guard sw
  have pc : u.cpu.RIP = op.pc := same.pc.trans ip
  obtain ⟨move,safe,boundary⟩ := op.ordinary he pc h.boundary h.ctx h.safe g a clear
  obtain ⟨dest,regs,mem⟩ := op.view same a
  have eq : (op.next u a).cpu.GPR = u.cpu.GPR := regs.trans same.regs.symm
  have flags : (op.next u a).cpu.RFLAGS = u.cpu.RFLAGS := by
    have raised : (raiseCpuSignal a u.cpu).RFLAGS = u.cpu.RFLAGS := by
      rcases a with _ | (_ | _) <;> rfl
    cases op <;> exact raised
  refine ⟨move,⟨boundary,op.context h.ctx ready h.bank a,safe,op.state h.stable h.fetch a,
    op.fetch h.fetch,op.returned h.returned,op.vector h.vector a,h.pci,?_,
    op.bank h.bank a,op.df h.df a,?_⟩,dest,regs,mem,flags.trans same.flags⟩
  · rw [eq]
    exact h.upper
  · rw [flags]
    exact h.flags

end Kernel.Proofs.Direct.PrepTables
