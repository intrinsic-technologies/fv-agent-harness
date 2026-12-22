import Kernel.Proofs.UserRunFault
import Kernel.Proofs.UserRunDelivery

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution RunSecurity
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

structure Checked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (c : PlatformState) (i : Fin 16) : Prop where
  source : Source i c
  attempt : Attempt w e sig k c i
  replay : BootPair.ModelReplay w e sig k c
  kind : ∀ t, BusStep e (raiseSignal (sig k) c) t →
    t.Event_Blocked.NMI_BLOCKED = false ∨ NmiEntry i e (raiseSignal (sig k) c) t

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a b c : PlatformState} {i : Fin 16} {s t : BusCpu}
  {r : UserInstr.Result Unit} {info : Exception_Info}

theorem Checked.gap (src : Source i c) (hw : valid w)
    (g : UserGap e (raiseSignal (sig k) c))
    (sync : Synchronous i e (raiseSignal (sig k) c)) : Checked w e sig b k c i :=
  ⟨src,of_sweep hw src.masked sync.outcome,sync.modelReplay hw,
    fun _ step => (noGap step g).elim⟩

theorem Checked.synchronous (src : Source i c) (hw : valid w)
    (sync : Synchronous i e (raiseSignal (sig k) c))
    (step : BusStep e (raiseSignal (sig k) c) t)
    (free : t.Event_Blocked.NMI_BLOCKED = false) : Checked w e sig b k c i := by
  refine ⟨src,of_sweep hw src.masked sync.outcome,sync.modelReplay hw,?_⟩
  intro u run
  rw [← bus_unique step run]
  exact .inl free

theorem Raised.checked (h : Raised i e (raiseSignal (sig k) c) info t) (hw : valid w)
    (src : Source i c) : Checked w e sig b k c i := by
  have raised := src.raise (sig k)
  obtain ⟨_,_,sync,step,ctrl,_⟩ := h.delivery raised
  exact .synchronous src hw sync step (ctrl.nmi raised.free)

omit [Kernel.Proofs.NetworkConfig] in
theorem normal_free (s : BusCpu) (h : UserInstr.Controls (fetchInput s) t)
    (free : s.Event_Blocked.NMI_BLOCKED = false) :
    (normalExit s t).Event_Blocked.NMI_BLOCKED = false :=
  (normal_controls s h).nmi free

theorem Fetched.checked (src : Source i c) (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (pass : CanFetch e (raiseSignal (sig k) c))
    (f : @Fetched (bindAt e (raiseSignal (sig k) c)) i
      (fetchInput (input e (raiseSignal (sig k) c))) r t) : Checked w e sig b k c i := by
  have raised := src.raise (sig k)
  letI : Bindings := bindAt e (raiseSignal (sig k) c)
  have post := f.post.1
  cases post with
  | gap tag =>
    have sync := fetch_gap pass raised.slot f
    have first := pass.actual
    exact .gap src hw (raw_gap raised.slot.user.cpl raised.slot.user.cs tag
      (step_external first.1 first.2 f.run)) sync
  | ok _ _ _ _ controls =>
    obtain ⟨sync,step⟩ := fetch_normal pass f
    exact .synchronous src hw sync step (normal_free _ controls raised.free)
  | fault _ _ _ _ _ _ _ _ _ _ _ =>
    exact (pass.raised raised he f).checked hw src

theorem Source.checked (src : Source i c) (atK : RunSecurity.At I w e sig b k c)
    (prior : Resume.Pending c → ∃ j < k, sig j = some .nmi)
    (decode : CanFetch e (raiseSignal (sig k) c) →
      @UserInstr.StrongReplay (bindAt e (raiseSignal (sig k) c)) i
        (fetchInput (input e (raiseSignal (sig k) c)))) : Checked w e sig b k c i := by
  have raised := src.raise (sig k)
  have he : EnvValid c6iMetalLayout e := atK.boot.2.1
  rcases raised.start he with take | pass | debug | ⟨gap,sync⟩
  · obtain ⟨_,ret,entry,replay,_⟩ := src.nmi atK prior take
    refine ⟨src,.inr ⟨_,ret⟩,replay,?_⟩
    intro t step
    rw [← bus_unique ret.step step]
    exact .inr entry
  · letI : Bindings := bindAt e (raiseSignal (sig k) c)
    obtain ⟨_,_,f⟩ := fetched (decode pass)
    exact f.checked src atK.boot.1 he pass
  · exact (debug.raised raised he).checked atK.boot.1 src
  · exact .gap src atK.boot.1 gap sync

end Kernel.Proofs.Direct.UserRun
