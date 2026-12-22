import Kernel.Proofs.RegistrySchedule
import Kernel.Proofs.ConsoleSafetyStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Direct
open Direct.Schedule.UserReturn
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {s : TraceStates} {k : Nat} {i : Fin 16} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {b a : PlatformState} {ip sp fl : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem FirstState.slotZero (h : FirstState s k) (first : Kernel.Proofs.Checked.FirstUser s k) :
    Resume.SlotZero k (s k) :=
  ⟨first.1,h.topology.1.2.1⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem unreplaced_at_return (h : Transport.notReplaced FsRun.lm s k i)
    (pc : (s k).cpu.RIP = 0x2071c6) : Transport.notReplaced FsRun.lm s (k+1) i := by
  intro j hj ring exec
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
  · exact h j lt ring exec
  · rw [pc] at exec
    exact absurd exec (by decide)

theorem raised_return (ready : SlotModel.Ready w e a) (h : AtReturn (input e a) ip sp fl)
    (signal : Option AsyncSignal) : AtReturn (input e (raiseSignal signal a)) ip sp fl := by
  have r := ready.raise signal
  rcases signal with _ | (_ | _)
  · exact h
  all_goals
    exact ⟨h.stack,h.sp,h.low,r.tables,h.cs,h.ss,
      ⟨h.data.ds,h.data.es,h.data.fs,h.data.gs,h.data.fsBase,h.data.gsBase⟩,h.vmx,h.nt⟩

theorem ServiceInput.scheduled (h : ServiceInput a.cpu.external)
    (ready : SlotModel.Ready w e a) (he : EnvValid c6iMetalLayout e)
    (state : traceWith e sig b k = a) (clear : ¬ Resume.Pending (raiseSignal (sig k) a))
    (pc : a.cpu.RIP = 0x2071c6) (atRet : AtReturn (input e a) ip sp fl)
    (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 0)
    (current : memLoad a.cpu.external 0x20d1f0 32 = 0)
    (pre : Console.PreUser (traceWith e sig b) k)
    (fresh : ∀ i : Fin 16, i.val < 3 → Transport.notReplaced FsRun.lm (traceWith e sig b) k i) :
    let run := traceWith e sig b
    Kernel.Proofs.Checked.FirstUser run (k+1) ∧ Resume.SlotZero (k+1) (run (k+1)) ∧
    FirstState run (k+1) ∧ ServiceInput (run (k+1)).cpu.external := by
  have mem := (raised_fields (sig k) a).2.2.2.2.1
  have fields := (raised_fields (sig k) a).2.2.2.2.2
  have loaded : ServiceInput (raiseSignal (sig k) a).cpu.external := by rw [mem]; exact h
  obtain ⟨step,user,cr3,cur,post,pres,nmi⟩ := loaded.iret (ready.raise _) he clear
    (fields.1.trans pc) (raised_return ready atRet _) (fields.2.2.1.trans root)
    (by rw [mem]; exact current)
  have edge : Edge e sig k a _ _ := step.retire
  have covered : CoveredPrefix e sig b k := fun j hj gap => pre j hj (gap_at_user gap)
  have next := (edge.actual state covered).2.1
  rw [← next] at user cr3 cur post pres nmi
  have first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) (k+1) :=
    ⟨user,pre.succ (by rw [state]; exact ready.core.priv)⟩
  have initial := post.first_user first
    (fun j hj => unreplaced_at_return (fresh j hj) (by rw [state,pc])) cr3 cur pres nmi
  exact ⟨first,initial.slotZero first,initial,post⟩

end Kernel.Proofs.Registry
