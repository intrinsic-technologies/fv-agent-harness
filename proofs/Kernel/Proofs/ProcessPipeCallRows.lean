import Kernel.Proofs.ProcessPipeCallOther
import Kernel.Proofs.ProcessPipeCallPair
import Kernel.Proofs.AssemblyTracePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy Kernel.Proofs.Direct.ProcessPipeCall
open Kernel.Proofs.Direct.ProcessRings (HeadSite Quiet)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {K : Addr → Prop}
  {J : Addr → UInt8 → Prop} {x : View} {t n j : Nat}
  {b a c start : PlatformState} {o : StepObs} {p : Fin 16}

def ReadRows (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) : Check := fun t a c _ =>
  ∀ s : TraceStates, s t = a → s (t+1) = c → ∀ q,
    (Quiet s t q ∧ ¬ HeadSite s t q) ∨ (row q = i ∧ Consume w e sig b t q)

def ConsumeCheck (C : Prop) (K : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) : Check := fun t a c o =>
  ReadCheck C K J w e sig t a c o ∧ ReadRows w e sig b i t a c o

theorem ReadRows.pause {i : Fin 16} (h : Trap.Interruption w e sig t a c o) :
    ReadRows w e sig b i t a c o := by
  rintro s rfl rfl q
  exact .inl ⟨pauseQuiet h q,fun site => pauseNotStore h (.inl ⟨site.2.1,site.2.2.2⟩)⟩

theorem ReadRows.silent {i : Fin 16}
    (fr : Frame FsRun.Records a.cpu.external c.cpu.external) (pc : a.cpu.RIP ≠ 0x20265b) :
    ReadRows w e sig b i t a c o := by
  rintro s rfl rfl q
  exact .inl ⟨recordsQuiet fr q,fun site => pc site.2.1⟩

theorem ReadRows.pair (h : ReadStore w e sig b p t a c o) :
    ReadRows w e sig b p t a c o := by
  rcases h with irq | ⟨⟨D,J,x,reg,step⟩,retired⟩
  · exact .pause irq
  intro s u v q
  by_cases eq : row q = p
  · exact .inr ⟨eq,retired q eq⟩
  rw [← u,← v] at step
  exact .inl (storeOther reg step eq)

theorem pairRows (avoid : ReadAvoid K p)
    (handler : Trap.Handler w e sig) (safe : Direct.HighCert.Protects w J)
    (atA : traceWith e sig b j = a) (cov : CoveredPrefix e sig b j)
    (initial : AtStore (fun _ => False) w e start x a)
    (ip : x.pc = 0x20265b) (reg : x.regs[12] = Pipe.countAddr p)
    (value : x.regs[0].setWidth 32 = Pipe.newHead p n x.ram)
    (len : x.regs[3] = bump n) (pos : 0 < n) (cap : n ≤ 4096)
    (le : n ≤ (Pipe.count x.ram p).toNat) :
    Resume.PlanCost e sig (ConsumeCheck C K J w e sig b p) 2 j a
      (fun t c => PairResult w e start p n x c ∧
        traceWith e sig b t = c ∧ CoveredPrefix e sig b t) := by
  have plan := pairPlan (C := C) avoid handler safe atA cov initial ip reg value len pos cap le
  refine (plan.onTrace (H := fun _ _ => True) (Q := ConsumeCheck C K J w e sig b p)
    atA cov trivial ?_).weaken (fun h => ⟨h.1,h.2.1,h.2.2.1⟩)
  intro _ _ _ _ _ step _ _ _
  exact ⟨⟨step.1,.pair step.2⟩,trivial⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
