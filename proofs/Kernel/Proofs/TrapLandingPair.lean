import Kernel.Proofs.TrapLandingPlan
import Kernel.Proofs.SlotModelTrapLive
import Kernel.Proofs.BootContinuationInterrupt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
variable {a b c : PlatformState} {o : StepObs} {t : BusCpu} {op : Form}

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.replays (h : Masked a) (r : MacLog.Replays e (normalized a)) :
    MacLog.Replays e a := by
  obtain ⟨m,ret,log⟩ := r
  letI : Bindings := bindAt e a
  have eq : cpuStep e a = cpuStep e (normalized a) := by
    exact h.cpu (e.uartStatus a.stepNum) a.cpu.external
  refine ⟨m,?_,?_⟩
  · unfold retiredMemory
    rw [eq]
    exact ret
  · rw [h.stores]
    exact log

omit [Kernel.Proofs.NetworkConfig] in
theorem Checked.replays {P : Check} (h : Checked e sig P k b c o)
    (logs : ∀ {j x y r}, P j x y r → MacLog.Replays e (raiseSignal (sig j) x)) :
    MacLog.Replays e (raiseSignal (sig k) b) := by
  rcases h with p | ⟨m,_,p⟩
  · exact logs p
  · have r := logs p
    rw [normalize_raise] at r
    exact (m.raise _).replays r

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.reexec (h : Masked a) (xs : BootPair.Reexec w e (normalized a) t) :
    BootPair.Reexec w e a t := by
  letI : Bindings := bindAt e a
  intro older m st fr
  obtain ⟨u,run,rep⟩ := xs older m st fr
  exact ⟨u,(step_sti (UserInstr.perturb (input e a) st m older) h.mask h.active h.event).trans run,rep⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Masked.delivery (h : Masked a) (p : BootPair.Delivery e (normalized a)) :
    BootPair.Delivery e a := by
  letI : Bindings := bindAt e a
  intro m st older fr
  exact (step_sti (UserInstr.perturb (input e a) st m older) h.mask h.active h.event).trans
    (p m st older fr)

theorem Masked.enter (h : Masked b) (p : let a := raiseSignal (sig k) (normalized b)
    RunNmi.Prepared (bindAt e a) (input e a)) : BootPair.ModelReplay w e sig k b := by
  have del := BootPair.Delivery.prepared (e := e) (a := raiseSignal (sig k) (normalized b)) p
  rw [normalize_raise] at del
  intro s source start model J y ctx
  exact BootPair.ModelReplay.nmiDelivery ((h.raise _).delivery del) ctx

theorem Masked.ordinary (h : Masked b) (r : Trap.Retirement w e sig k (normalized b) c o op) :
    BootPair.ModelReplay w e sig k b := by
  have back : UserRun.TrapBacked (raiseSignal (sig k) (normalized b)).cpu.external := by
    rw [(raised_fields (sig k) (normalized b)).2.2.2.2.1]
    exact r.back
  have eq := view_raise (sig k) (normalized b)
  have pc : (raiseSignal (sig k) (normalized b)).cpu.RIP = (normalized b).cpu.RIP :=
    congrArg View.pc eq
  obtain ⟨_,_,xs⟩ := Trap.reexec (op := op) (r.before.raise _) back r.clear
    (pc.symm ▸ r.site) (eq.symm ▸ r.guard)
  rw [normalize_raise] at xs
  intro s source start model J y ctx
  exact BootPair.ModelReplay.reexec ((h.raise _).reexec xs) ctx

omit [Kernel.Proofs.NetworkConfig] in
private theorem reexec_leave (hw : valid w) (f : BusCpu → BusCpu)
    (mem : (f (input e a)).external.ram = a.cpu.external)
    (same : ∀ st m older, f (UserInstr.perturb (input e a) st m older) =
      UserInstr.perturb (f (input e a)) st m older)
    (step : letI : Bindings := bindAt e a
      ∀ (u : Uart.Bus) trace, Frame InterruptReplay.Region a.cpu.external u.ram →
        let q := RunNmi.alternateInput (input e a) u trace
        X86.Machine.step q = some (.next (f q))) :
    BootPair.Reexec w e a (f (input e a)) := by
  letI : Bindings := bindAt e a
  intro older m st fr
  have hf : Frame InterruptReplay.Region a.cpu.external m :=
    fun p hp => fr p (BootPair.regularInterrupt hw hp)
  refine ⟨f (UserInstr.perturb (input e a) st m older),
    step ⟨m,st,[],[]⟩ (a.cpu.traceEventsRev ++ older) hf,?_⟩
  rw [same]
  exact BootPair.Replayed.readOnly st older mem fr

theorem Masked.leave {x : X86.State Ram} (h : Masked b)
    (p : let a := raiseSignal (sig k) (normalized b)
      RunNmi.Returning (bindAt e a) x (input e a)) :
    BootPair.ModelReplay w e sig k b := by
  rw [normalize_raise] at p
  intro s source start model J y ctx
  let a := normalized (raiseSignal (sig k) b)
  letI : Bindings := bindAt e a
  exact BootPair.ModelReplay.reexec ((h.raise _).reexec
    (reexec_leave (e := e) (a := a) ctx.boot.1 (RunNmi.leave x) rfl
      (fun _ _ _ => rfl) (fun u trace fr => (p.region u trace fr).step))) ctx

theorem Masked.leaveNull {x : X86.State Ram} (h : Masked b)
    (p : let a := raiseSignal (sig k) (normalized b)
      RunNmi.ReturningNull (bindAt e a) x (input e a)) :
    BootPair.ModelReplay w e sig k b := by
  rw [normalize_raise] at p
  intro s source start model J y ctx
  let a := normalized (raiseSignal (sig k) b)
  letI : Bindings := bindAt e a
  exact BootPair.ModelReplay.reexec ((h.raise _).reexec
    (reexec_leave (e := e) (a := a) ctx.boot.1 (RunNmi.leaveNull x) rfl
      (fun _ _ _ => rfl) (fun u trace fr => (p.region u trace fr).step))) ctx

end Kernel.Proofs.Direct.SlotModel.TrapLanding
