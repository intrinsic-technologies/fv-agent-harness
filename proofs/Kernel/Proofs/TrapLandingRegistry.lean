import Kernel.Proofs.TrapLandingRegistryPlan
import Kernel.Proofs.FsRunEdges
import Kernel.Proofs.RunServiceDebug
import Kernel.Proofs.TrapLandingCleanCall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Registry Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {j k n : Nat} {i : Fin 16} {ip : Addr} {b c d : PlatformState}
variable {o : StepObs} {owners : FsRun.Owners}

namespace TrapLanding.Debug

omit [Kernel.Proofs.NetworkConfig] in
theorem filesOfInputs (fr : Frame Inputs c.cpu.external d.cpu.external) :
    Frame Registry.fileBytes c.cpu.external d.cpu.external := by
  apply fr.mono
  intro p hp
  have bounds := Registry.file_bounds hp
  exact Inputs.bss (by unfold inBSS; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem rolesOfInputs (fr : Frame Inputs c.cpu.external d.cpu.external) :
    Frame Registry.roleBytes c.cpu.external d.cpu.external :=
  fr.mono fun _ hp => .inl (role_workspace hp)

theorem Physical.uart (h : Physical w e sig k c d o) : o.uartWrites = [] := by
  rcases h with p | ⟨_,_,db,_,eq⟩
  · exact p.step.live.uart
  have quiet : (complete e (raiseSignal (sig k) c)
      (UserFault.debugResult e (raiseSignal (sig k) c))).2.uartWrites = [] :=
    congrArg List.reverse db.retirement.uart
  rw [eq] at quiet
  exact quiet

theorem Physical.files (h : Physical w e sig k c d o) :
    Frame Registry.fileBytes c.cpu.external d.cpu.external :=
  filesOfInputs h.passage.inputs

theorem Physical.roleFrame (h : Physical w e sig k c d o) :
    Frame Registry.roleBytes c.cpu.external d.cpu.external :=
  rolesOfInputs h.passage.inputs

theorem Logged.Checked.quiet (h : Logged.Checked w e sig k c d o) :
    RunMac.BeforeStore e (raiseSignal (sig k) c) ∧ o.mmioWrites = [] :=
  ⟨h.2,h.1.device.1⟩

end TrapLanding.Debug

namespace SysTransition
open TrapLanding.Debug

theorem IssuedCall.entryControl (h : IssuedCall w e sig b j i n ip) :
    ∃ cost, (cost = 0 ∨ cost = 13) ∧
      Resume.PlanCost e sig (Visits.Controlled (Logged.Checked w e sig))
        cost (j+1) (traceWith e sig b (j+1)) (AtDispatchEntry w e sig b j i ip) := by
  rcases h.call.dispatch with ⟨_,ready⟩ | ⟨_,pending,db⟩
  · exact ⟨0,.inl rfl,.here (h.direct ready)⟩
  have work := Visits.plan h.env pending db h.clean h.start.off h.call.conditions
  exact ⟨13,.inr rfl,work.weaken fun endState => h.resumed endState⟩

theorem IssuedCall.registry (h : IssuedCall w e sig b j i n ip)
    (steps : Span e sig (PC.protect (Logged.Checked w e sig))
      (j+1) (traceWith e sig b (j+1)) k d)
    (old : FsRun.Channels (traceWith e sig b) j owners) :
    Roles (traceWith e sig b) k ∧ FsRun.Channels (traceWith e sig b) k owners := by
  let s := traceWith e sig b
  have first : Registry.ChannelFrame s j := Registry.ChannelFrame.of_frames
    (filesOfInputs h.call.frame) (rolesOfInputs h.call.frame)
  have user : (s j).cpu.CPL = 3 := h.call.entered.1
  have roles : Roles s (j+1) :=
    h.start.origin.roles.advance (.frame (rolesOfInputs h.call.frame)) (by
      intro kernel
      have bad := user.symm.trans kernel
      contradiction)
  have path := steps.traced (b₀ := b) rfl h.covered
  have le := steps.fold (fun t _ => j < t) (Nat.lt_succ_self _)
    (fun _ _ _ _ prev _ _ => Nat.lt_succ_of_lt prev)
  have advance (t : Nat) (lo : j < t) (hi : t < k) :
      Roles s t ∧ FsRun.Channels s t owners → Roles s (t+1) ∧ FsRun.Channels s (t+1) owners := by
    obtain ⟨⟨edge,_⟩,skip⟩ := path.2.2 t lo hi
    have same : Registry.ChannelFrame s t := .of_frames edge.files edge.roleFrame
    rintro ⟨prev,channels⟩
    exact ⟨prev.advance (.frame edge.roleFrame) (fun _ bad => (skip bad).elim),
      channels.frame_after ⟨j,Nat.le_of_lt lo,user⟩ (fun _ => skip) same.same same.live
        (fun slot _ => same.original slot)⟩
  have all (t : Nat) (lo : j < t) (hi : t ≤ k) : Roles s t ∧ FsRun.Channels s t owners := by
    induction t with
    | zero => omega
    | succ t ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lo) with rfl | earlier
      · exact ⟨roles,first.channels user old⟩
      exact advance t earlier hi (ih earlier (by omega))
  exact all k le (Nat.le_refl _)

end SysTransition

end Kernel.Proofs.Direct.SlotModel
