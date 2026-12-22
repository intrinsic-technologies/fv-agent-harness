import Kernel.Proofs.Assembly
import Kernel.Proofs.FsRunPreserve
import Kernel.Proofs.RegistryChannels
import Kernel.Proofs.FsRunHistory
import Kernel.Proofs.SysTransitionRequest

namespace Kernel.Proofs.Direct.Assembly
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

open FsRun Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.SymbolRegions
open Kernel.Spec.Guarantees.Transport

theorem recordFiles {m n : Ram} (frame : Frame Records m n)
    (files : FdTables m) (balance : Balanced m) (ends : Ends m) :
    FdTables n ∧ Balanced n ∧ Ends n := by
  have bytes : Frame TableBytes m n := frame.mono fun _ hp => hp.records
  have same := TableBytes.channels bytes
  refine ⟨FdTables.stable ?_ files, balance.frame ?_ same.refs, ends.keep ?_ ?_⟩
  · have bounds : ∀ r ∈ fdInvSupport, 0x20d210 ≤ r.start ∧ r.start + r.size ≤ 0x222ae0 :=
      by decide +kernel
    intro reg hr j hj
    have := bounds reg hr
    symm
    apply frame
    unfold Records
    rw [addr_nat (by omega)]
    omega
  · intro j d
    rw [fd_low,fd_low,same.fd]
  · intro j
    rw [TableBytes.ofile bytes]
    exact ⟨Iff.rfl,rfl,rfl⟩
  · intro q
    rw [TableBytes.header bytes]
    exact ⟨rfl,rfl,rfl⟩

theorem recordGuards {m n : Ram} (frame : Frame Records m n) :
    Frame SlotModel.SysTransition.GuardBytes m n := by
  apply frame.mono
  intro p hp
  unfold Records
  rcases hp with h | ⟨j,h⟩ <;> unfold Window at h <;> omega

theorem recordHistory {s : TraceStates} {owner : Owners}
    (roles : ProcessRun.Roles s k) (channels : Channels s k owner)
    (seen : ∃ j ≤ k, (s j).cpu.CPL = 3)
    (skip : (s k).cpu.CPL = 0 → (s k).cpu.RIP ≠ ProcessRun.lm.execCloexecPc)
    (frame : Frame Records (s k).cpu.external (s (k+1)).cpu.external) :
    ProcessRun.Roles s (k+1) ∧ Channels s (k+1) owner := by
  have files : Frame Registry.fileBytes (s k).cpu.external (s (k+1)).cpu.external := by
    apply frame.mono
    intro p hp
    unfold Records
    rcases hp with ⟨i,h⟩ | h
    · unfold Window at h
      omega
    · omega
  have regs : Frame ProcessRun.RoleBytes (s k).cpu.external (s (k+1)).cpu.external :=
    (recordGuards frame).mono fun _ hp => .inr hp
  have fr : Registry.ChannelFrame s k := .of_frames files regs
  exact ⟨roles.advance (.frame regs) (fun ker eq => (skip ker eq).elim),
    channels.frame_after seen skip fr.same fr.live (fun j _ => fr.original j)⟩

variable [Kernel.Proofs.NetworkConfig]

theorem recordFixed {s : TraceStates}
    (h : ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel s k)
    (seen : ∃ j ≤ k, (s j).cpu.CPL = 3)
    (frame : Frame Records (s k).cpu.external (s (k+1)).cpu.external) :
    ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel s (k+1) := by
  apply h.step_files seen
  apply frame.mono
  intro p hp
  unfold Records
  rcases hp with ⟨i,h⟩ | h
  · unfold Window at h
    omega
  · omega

theorem userRecords (edge : UserRun.UserEdge w e sig b i k x y o) :
    Frame Records x.cpu.external y.cpu.external := by
  apply edge.frame.mono
  intro p hp
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold Records at hp
  omega

theorem User.rebuild (src : User w e sig b k x i)
    (cpu : UserRun.AtUser w sig l i y)
    (fr : Frame Records x.cpu.external y.cpu.external)
    (roles : ProcessRun.Roles (traceWith e sig b) l)
    (channels : ∃ owner, Channels (traceWith e sig b) l owner)
    (tables : UserRun.TableFrame x y) (device : Device w e sig b l y)
    (fixed : ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) l) :
    User w e sig b l y i := by
  obtain ⟨files,bal,ends⟩ :=
    recordFiles fr src.system.files src.system.balanced src.system.ends
  have guards := recordGuards fr
  have state := ProcessRun.role_eq (b := x) (c := y) (off := ProcessRun.lm.procStateOff)
    (guards.mono fun _ hp => .inr hp) i (by decide) (by decide)
  exact ⟨cpu,⟨roles,channels,files,bal,ends,src.system.tables.trans tables,cpu.ready.memory,device,fixed⟩,
    Eq.trans state src.runnable,(SlotModel.SysTransition.same_current guards).trans src.current⟩

end Kernel.Proofs.Direct.Assembly
