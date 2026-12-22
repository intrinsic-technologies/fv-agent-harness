import Kernel.Proofs.ProcessRunGuard
import Kernel.Proofs.FsRunScans
import Kernel.Proofs.FsRunSpace

namespace Kernel.Proofs.Direct.FsRun.Count
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

theorem ip2023d0 : Site 0x2023d0 (ProcessRun.cmpDword (.base 0 (.d32 0x212960)) 1) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

abbrev Loop (x : View) (i : Nat) := Scan x i (PipeCreate.freeCount x.ram i)

variable {i p : Nat} {x y : View} {ret : Addr}

theorem cycle (hi : i < 128) (h : Loop x i y) : Cert 4 y (Loop x (i+1)) := by
  have pc : y.pc = 0x2023d0 := h.pc.trans (ite_eq_right (Nat.ne_of_lt hi))
  apply Cert.atPc pc
  refine .issue ip2023d0 rfl ?_ fun _ => ?_
  · change Inside Inputs (y.regs[0]+0x212960) 4
    rw [h.ax,address]
    exact safe hi
  · change Cert 3 ⟨0x2023d7,y.regs,
      (cmpSpec (memLoad y.ram (y.regs[0]+0x212960) 32) 1).store y.flags,y.ram⟩ _
    rw [h.ax,address,h.ram]
    unfold Loop
    rw [PipeCreate.freeCount]
    exact accumulate (x := x) (y := ⟨0x2023d7,y.regs,
      (cmpSpec (memLoad x.ram (openFileAddr lm i) 32) 1).store y.flags,x.ram⟩)
      (refs := memLoad x.ram (openFileAddr lm i) 32)
      hi (Nat.le_trans (free_bound _ _) (Nat.le_of_lt hi)) rfl h.ax h.cx h.rest rfl
      (StatusFlags.ofRFLAGS_store _ _)

theorem scan (pc : x.pc = 0x2023c0) : Cert 515 x (Loop x 128) := by
  refine (entry pc).bind (m := 4*128) ?_
  intro y start
  exact Cert.iterate (Loop x) (fun hi h => cycle hi h) (i := 0) 128 rfl start

theorem run (pc : x.pc = 0x2023c0) :
    Cert 518 x (Space x (PipeCreate.freeCount x.ram 128)) :=
  (scan pc).bind (m := 3) (fun _ h => space h (free_bound _ _))

theorem exhausted (pc : x.pc = 0x2023c0)
    (full : PipeCreate.freeCount x.ram 128 < 2)
    (stack : Inside Inputs x.regs[4] 8) (word : memLoad x.ram x.regs[4] 64 = ret)
    (low : ret.toNat < 2^30) : Cert 519 x (Rejected x ret) :=
  (run pc).bind (m := 1) (fun _ h => h.reject full stack word low)

theorem boot (pc : x.pc = 0x2023c0) (rows : BootPipes p x.ram) :
    Cert 518 x (fun z => z.pc = 0x2023f0 ∧ z.regs[0] = emfile ∧
      z.regs[1] = bump (128-2*p) ∧ KeepsRegs [0,1] x.regs z.regs ∧ z.ram = x.ram) := by
  refine (run pc).weaken ?_
  intro z h
  exact ⟨h.pc.trans (ite_eq_right (Nat.not_lt.mpr rows.enough)),h.ax,
    h.cx.trans (congrArg bump (rows.rows.remaining (Nat.le_refl _))),h.rest,h.ram⟩

end Kernel.Proofs.Direct.FsRun.Count
