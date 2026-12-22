import Kernel.Proofs.AssemblySliceCostPeer
import Kernel.Proofs.FlowCertAssemblyPeerSelect
import Kernel.Proofs.FlowCertAssemblyPeerRestore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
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

open SlotModel.SysTransition (PidVisit PidFresh slotNum)
open SlotModel.Schedule (stateWord modeAddr successor owner)
open ProcessRun (fieldAddr field field_load lm)
open RunGuardCold (FirstStop adminPath)
variable {j t n : Nat} {ip entry sp : Addr} {v : Fin 16}

open Direct.Schedule (Logged ChangeDetail)
open SlotModel.Schedule (PeerChanged peer_plan scanFirst RunAt ChangeBytes HeldBytes)
open SlotModel.SysTransition (FastResult ExitRecord)
variable {c a : PlatformState} {u : Nat} {ret addr f : Addr}

open Direct.SysTransition (sanitize returnFlags fetchedFlags)
open SlotModel.SysTransition (pidValue)
open SlotModel.Schedule (Parked held_answer)

structure ServiceReply (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (l : Nat) (y : PlatformState) (a : PlatformState) : Prop where
  number : regRax a.cpu = 1
  source : ∃ j pc m d, PidVisit w e sig b j 3 0 pc m d ∧ m ≤ l ∧
    Frame (HeldBytes 0) d.cpu.external y.cpu.external ∧
    field (traceWith e sig b j) 0 lm.procPidOff = 1 ∧
    a.cpu.RIP = pc ∧ regRsp a.cpu = regRsp (traceWith e sig b j).cpu ∧
    a.cpu.RFLAGS = returnFlags (sanitize (fetchedFlags (traceWith e sig b j).cpu.RFLAGS))

theorem SavedService.reply (s : SavedService w e sig b l y)
    (out : SavedVisit w e sig 2 0 0x2070b2 0 239 l y u a) :
    ServiceReply w e sig b l y a := by
  obtain ⟨j,pc,m,d,p,le,held,_,pid⟩ := s.original
  have words := held_answer held p.queued.answer.words
  obtain ⟨rip,flags,rsp,_⟩ := words.user (traceWith e sig b j).cpu p.issued.start.origin.regs
  obtain ⟨pc',sp',flags'⟩ := out.frame
  rw [flags] at flags'
  exact ⟨out.answer s.parked,j,pc,m,d,p,le,held,pid,pc'.trans rip,sp'.trans rsp,flags'⟩

end Kernel.Proofs.Direct.Assembly.Slice
