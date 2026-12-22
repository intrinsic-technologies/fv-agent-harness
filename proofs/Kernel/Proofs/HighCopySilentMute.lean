import Kernel.Proofs.HighCopySilentRule
import Kernel.Proofs.RunMacDevice
import Kernel.Proofs.PortCodecResetPC
import Kernel.Proofs.NicExecFlagJournal
import Kernel.Proofs.NicExecProtectedClear

namespace Kernel.Proofs.Direct.RunIngress.Mute
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry MacLog
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def Keep (_w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (P : Check) : Check :=
  fun k x z o => P k x z o ∧ Untouched (storesAt e (raiseSignal (sig k) x))

abbrev Plan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (P : Check) :=
  Resume.Plan e sig (Keep w e sig P)

abbrev PlanCost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (P : Check) :=
  Resume.PlanCost e sig (Keep w e sig P)

class Safe (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (P : Check) : Prop where
  good : ∀ {k x z o}, Edge e sig k x z o → P k x z o → Untouched (storesAt e (raiseSignal (sig k) x))

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check}
  {i n : Nat} {x : PlatformState} {R : Resume.Post}

theorem project (w : InitialWorld) (path : Plan w e sig P i x R)
    (f : ∀ k x y o, Edge e sig k x y o → P k x y o → Q k x y o) : Plan w e sig Q i x R :=
  Resume.Plan.map path fun _ _ _ _ edge step => ⟨f _ _ _ _ edge step.1,step.2⟩

theorem projectCost (w : InitialWorld) (path : PlanCost w e sig P n i x R)
    (f : ∀ k x y o, Edge e sig k x y o → P k x y o → Q k x y o) : PlanCost w e sig Q n i x R :=
  Resume.PlanCost.map path fun _ _ _ _ edge step => ⟨f _ _ _ _ edge step.1,step.2⟩

theorem history (w : InitialWorld) (path : PlanCost w e sig P n i x R) :
    PlanCost w e sig P n i x (fun j c => Span e sig P i x j c ∧ i+n ≤ j ∧ R j c) :=
  (Resume.PlanCost.history path).weaken fun out =>
    ⟨out.1.map (fun _ _ _ _ _ step => step.1),out.2⟩

theorem paired [Kernel.Proofs.NetworkConfig] (w : InitialWorld) {v : InitialWorld} {H : Resume.Post}
    (path : Plan w e sig P i x R) (start : H i x)
    (step : ∀ {k a d obs}, Edge e sig k a d obs → P k a d obs → H k a →
      BootPair.ModelReplay v e sig k a ∧ H (k+1) d) :
    Plan w e sig (BootPair.Paired v e sig P) i x (fun j c => R j c ∧ H j c) :=
  (BootPair.planPairedWith path start (fun edge hit => step edge hit.1)).map
    fun _ _ _ _ _ q => ⟨⟨q.1.1,q.2⟩,q.1.2⟩

end

namespace W
variable (w : InitialWorld)

theorem Plan.here {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {i : Nat}
    {b : PlatformState} {R : Resume.Post} (r : R i b) : Mute.Plan w e sig P i b R :=
  Resume.Plan.here r

theorem Plan.bind {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {i : Nat}
    {b : PlatformState} {R S : Resume.Post} (h : Mute.Plan w e sig P i b R)
    (f : ∀ {j : Nat} {c : PlatformState}, R j c → Mute.Plan w e sig P j c S) :
    Mute.Plan w e sig P i b S :=
  Resume.Plan.bind h f

theorem Plan.weaken {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {i : Nat}
    {b : PlatformState} {R S : Resume.Post} (h : Mute.Plan w e sig P i b R)
    (f : ∀ {j : Nat} {c : PlatformState}, R j c → S j c) : Mute.Plan w e sig P i b S :=
  Resume.Plan.weaken h f

theorem Plan.map {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check} {i : Nat}
    {b : PlatformState} {R : Resume.Post} (h : Mute.Plan w e sig P i b R)
    (f : ∀ (k : Nat) (x y : PlatformState) (o : StepObs), Edge e sig k x y o → P k x y o → Q k x y o) :
    Mute.Plan w e sig Q i b R :=
  Mute.project w h f

theorem PlanCost.bind {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {n m i : Nat}
    {b : PlatformState} {R S : Resume.Post} (h : Mute.PlanCost w e sig P n i b R)
    (f : ∀ {j : Nat} {c : PlatformState}, R j c → Mute.PlanCost w e sig P m j c S) :
    Mute.PlanCost w e sig P (n+m) i b S :=
  Resume.PlanCost.bind h f

theorem PlanCost.weaken {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {i n : Nat}
    {b : PlatformState} {R S : Resume.Post} (h : Mute.PlanCost w e sig P n i b R)
    (f : ∀ {j : Nat} {c : PlatformState}, R j c → S j c) : Mute.PlanCost w e sig P n i b S :=
  Resume.PlanCost.weaken h f

theorem PlanCost.map {e : PlatformEnv} {sig : SignalSchedule} {P Q : Check} {i n : Nat}
    {b : PlatformState} {R : Resume.Post} (h : Mute.PlanCost w e sig P n i b R)
    (f : ∀ (k : Nat) (x y : PlatformState) (o : StepObs), Edge e sig k x y o → P k x y o → Q k x y o) :
    Mute.PlanCost w e sig Q n i b R :=
  Mute.projectCost w h f

theorem PlanCost.plan {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {i n : Nat}
    {b : PlatformState} {R : Resume.Post} (h : Mute.PlanCost w e sig P n i b R) :
    Mute.Plan w e sig P i b R :=
  Resume.PlanCost.plan h

theorem PlanCost.history {e : PlatformEnv} {sig : SignalSchedule} {P : Check} {i n : Nat}
    {b : PlatformState} {R : Resume.Post} (h : Mute.PlanCost w e sig P n i b R) :
    Mute.PlanCost w e sig P n i b (fun j c => Span e sig P i b j c ∧ i+n ≤ j ∧ R j c) :=
  Mute.history w h

theorem planPairedWith [Kernel.Proofs.NetworkConfig] {v : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {i : Nat} {b : PlatformState} {P : Check} {H R : Resume.Post}
    (path : Mute.Plan w e sig P i b R) (start : H i b)
    (step : ∀ {k : Nat} {a d : PlatformState} {obs : StepObs}, Edge e sig k a d obs → P k a d obs →
      H k a → BootPair.ModelReplay v e sig k a ∧ H (k+1) d) :
    Mute.Plan w e sig (BootPair.Paired v e sig P) i b (fun j c => R j c ∧ H j c) :=
  Mute.paired w path start step

end W

section
variable [Kernel.Proofs.NetworkConfig]
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

instance safeGuarded : Safe w e sig (NicExec.Guarded w e sig) :=
  ⟨fun _ q => (RunMac.BeforeStore.ordinary q).skip.bytes⟩
instance safeFlowGuarded : Safe w e sig (FlowCert.Guarded w e sig) :=
  ⟨fun _ q => (RunMac.BeforeStore.flow q).skip.bytes⟩
instance safeLoad : Safe w e sig (NicAdmin.LoadCheck w e sig) :=
  ⟨fun _ q => (RunMac.BeforeStore.poll q).skip.bytes⟩
instance safeBar : Safe w e sig (NicBar.Checked w e sig) :=
  ⟨fun _ q => (RunMac.BeforeStore.bar q).skip.bytes⟩
instance safeProtect {P : Check} [Safe w e sig P] : Safe w e sig (PC.protect P) :=
  ⟨fun edge q => Safe.good (w := w) (P := P) edge q.1⟩
instance safePaired {v : InitialWorld} {P : Check} [Safe w e sig P] :
    Safe w e sig (BootPair.Paired v e sig P) :=
  ⟨fun edge q => Safe.good (w := w) (P := P) edge q.1⟩
instance safeTracked : Safe w e sig (RunGuardCold.Tracked w e sig) :=
  ⟨fun _ q => (RunMac.Skip.ofWindows q.2).bytes⟩
instance safeInit : Safe w e sig (NicExec.InitCheck w e sig) :=
  ⟨fun edge q => by
    rcases q with q | q
    · exact Safe.good (w := w) (P := NicExec.Guarded w e sig) edge q
    · exact Safe.good (w := w) (P := NicBar.Checked w e sig) edge q⟩
instance safeStop : Safe w e sig (NicExec.StopStep w e sig) :=
  ⟨fun edge q => by
    rcases q with q | q
    · exact NicExec.ClearStep.noMac q
    · exact Safe.good (w := w) (P := NicBar.Checked w e sig) edge q⟩
instance safeRead : Safe w e sig (NicAdmin.ReadCheck w e sig) :=
  ⟨fun edge q => by
    rcases q with q | q | q | q
    · exact Safe.good (w := w) (P := NicExec.Guarded w e sig) edge q
    · exact Safe.good (w := w) (P := FlowCert.Guarded w e sig) edge q
    · exact Safe.good (w := w) (P := NicAdmin.LoadCheck w e sig) edge q
    · exact Safe.good (w := w) (P := NicBar.Checked w e sig) edge q⟩
instance safeAdmin : Safe w e sig (NicExec.AdminCheck w e sig) :=
  ⟨fun edge q => by
    rcases q with q | q | q
    · exact Safe.good (w := w) (P := FlowCert.Guarded w e sig) edge q
    · exact Safe.good (w := w) (P := NicBar.Checked w e sig) edge q
    · exact Safe.good (w := w) (P := NicExec.Guarded w e sig) edge q⟩
end

theorem lift (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (P : Check) (i : Nat)
    (b : PlatformState) (R : Resume.Post) [Safe w e sig P] (h : Resume.Plan e sig P i b R) :
    Mute.Plan w e sig P i b R :=
  h.map fun _ _ _ _ edge step => ⟨step,Safe.good (w := w) (P := P) edge step⟩

theorem liftCost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (n i : Nat) (b : PlatformState) (R : Resume.Post) [Safe w e sig P]
    (h : Resume.PlanCost e sig P n i b R) : Mute.PlanCost w e sig P n i b R :=
  h.map fun _ _ _ _ edge step => ⟨step,Safe.good (w := w) (P := P) edge step⟩

mute_check PortCodec.bootResetPC

end Kernel.Proofs.Direct.RunIngress.Mute
