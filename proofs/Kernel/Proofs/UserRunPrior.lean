import Kernel.Proofs.SlotModelKernel
import Kernel.Proofs.SlotModelTrapLive
import Kernel.Proofs.UserFaultKernelEdge
import Kernel.Proofs.UserInstrPaths
import Kernel.Proofs.UserRunDelivery
import Kernel.Proofs.UserRunFault

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

def Prior (sig : SignalSchedule) (k : Nat) (b : PlatformState) : Prop :=
  Resume.Pending b → ∃ j < k, sig j = some .nmi

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j : Nat} {a b c d : PlatformState} {i : Fin 16} {t u : BusCpu}
  {info : Exception_Info} {o : StepObs} {op : Form}

omit [Kernel.Proofs.NetworkConfig] in
theorem Prior.clear (free : ¬ Resume.Pending b) : Prior sig k b :=
  fun pending => (free pending).elim

omit [Kernel.Proofs.NetworkConfig] in
theorem Prior.next (h : Prior sig k b) (carry : Resume.Carries sig k b c) : Prior sig (k+1) c := by
  intro pending
  rcases (Resume.pending_raised _ _).mp (carry pending) with now | ⟨_,old⟩
  · exact ⟨k,Nat.lt_succ_self _,now⟩
  obtain ⟨j,lt,arr⟩ := h old
  exact ⟨j,Nat.lt_succ_of_lt lt,arr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Prior.fixed (off : ¬ Resume.Pending (raiseSignal (sig k) b))
    (same : fixedPart c.cpu = fixedPart (raiseSignal (sig k) b).cpu) : Prior sig (k+1) c := by
  have ev : c.cpu.Current_Event = (raiseSignal (sig k) b).cpu.Current_Event :=
    congrArg (·.Current_Event) same
  exact Prior.clear fun pending => off (ev.symm.trans pending)

theorem Prior.kernel (h : SlotModel.KernelChecked w e sig k b c o) : Prior sig (k+1) c := by
  rcases h with irq | ⟨_,ret⟩
  · cases irq with
    | enter p =>
      apply Prior.clear
      unfold Resume.Pending
      rw [SlotModel.stepCpu p.trip.enter (RunNmi.uniform_enter p.prepared).1]
      intro bad
      change Asynchronous_Event_Type.No_Event = .NMI_Event at bad
      contradiction
    | leave p =>
      intro pending
      obtain ⟨n,_,lt,hit⟩ := p.consumes.2 pending
      exact ⟨n,lt,hit⟩
  · exact Prior.fixed ret.clear ret.fixed

theorem Prior.trap (h : SlotModel.Trap.Retirement w e sig k b c o op) : Prior sig (k+1) c :=
  Prior.fixed h.clear h.fixed

theorem Prior.block (h : Prior sig j a)
    (path : Span e sig (SlotModel.KernelChecked w e sig) j a k c) : Prior sig k c :=
  path.fold (Prior sig) h fun _ _ _ _ _ _ chk => .kernel chk

omit [Kernel.Proofs.NetworkConfig] in
theorem Prior.debug (h : Prior sig k c) (e : PlatformEnv) :
    let a := raiseSignal (sig k) c
    Prior sig (k+1) (complete e a (UserFault.debugResult e a)).1 :=
  h.next fun hp => hp

omit [Kernel.Proofs.NetworkConfig] in
theorem Raised.event (h : Raised i e a info t) (src : Source i a)
    (ev : t.Current_Event = a.cpu.Current_Event) (step : BusStep e a u) :
    u.Current_Event = a.cpu.Current_Event := by
  obtain ⟨_,_,_,actual,_⟩ := h.delivery src
  rw [← RunSecurity.bus_unique actual step]
  unfold faultExit
  split <;> exact ev

omit [Kernel.Proofs.NetworkConfig] in
theorem pathFetched [Bindings] {s : BusCpu} (h : UserInstr.PathReplay i s) :
    ∃ r u, Fetched i s r u ∧ UserInstr.PathExit i s r u := by
  obtain ⟨r,v,run,post,again⟩ := h
  refine ⟨r,v,⟨run,post.1,?_⟩,post⟩
  intro st m es eq back
  obtain ⟨z,alt,repl,out⟩ := again st m es eq back
  exact ⟨z,alt,repl,out.1⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem CanFetch.event (pass : CanFetch e a) (src : Source i a) (he : EnvValid c6iMetalLayout e)
    (decode : @UserInstr.PathReplay (bindAt e a) i (fetchInput (input e a))) (step : BusStep e a u) :
    u.Current_Event = a.cpu.Current_Event := by
  letI : Bindings := bindAt e a
  obtain ⟨_,_,f,post⟩ := pathFetched decode
  have out := f.post.1
  cases out with
  | gap tag =>
    have first := pass.actual
    exact (RunSecurity.noGap step (raw_gap src.slot.user.cpl src.slot.user.cs tag
      (step_external first.1 first.2 f.run))).elim
  | ok _ _ _ _ _ =>
    rw [← RunSecurity.bus_unique (fetch_normal pass f).2 step]
    unfold normalExit
    split <;> exact (post.2.2 trivial).event
  | fault _ _ _ _ _ _ _ _ _ _ _ =>
    exact (pass.raised src he f).event src (post.2.2 trivial).event step

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.carries (src : Source i b) (he : EnvValid c6iMetalLayout e)
    (decode : CanFetch e (raiseSignal (sig k) b) →
      @UserInstr.PathReplay (bindAt e (raiseSignal (sig k) b)) i
        (fetchInput (input e (raiseSignal (sig k) b))))
    (step : BusStep e (raiseSignal (sig k) b) u) :
    Resume.Carries sig k b (complete e (raiseSignal (sig k) b) u).1 := by
  have raised := src.raise (sig k)
  intro pending
  rcases raised.start he with take | pass | debug | ⟨gap,_⟩
  · exact take.event
  · exact (pass.event raised he (decode pass) step).symm.trans pending
  · exact ((debug.raised raised he).event raised rfl step).symm.trans pending
  · exact (RunSecurity.noGap step gap).elim

end Kernel.Proofs.Direct.UserRun
