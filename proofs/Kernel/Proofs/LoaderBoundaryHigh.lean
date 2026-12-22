import Kernel.Proofs.LoaderBoundaryPlan
import Kernel.Proofs.HighCertScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
  {a b c : PlatformState} {o : StepObs} {J : Addr → UInt8 → Prop}
  {x : View} {Q : View → Prop}

structure Linked (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) : Prop
    extends toHigh : HighCert.Ready w e b where
  present : Present b.cpu.external

theorem Linked.low (h : Linked w e b) : Ready w e b := ⟨h.toHigh.toReady,h.present⟩

theorem Linked.afterLow (h : Linked w e b) (k : Kept b c) (post : Ready w e c) :
    Linked w e c :=
  ⟨⟨post.toReady,k.root.trans h.root,h.tables.keep k.tables,k.dma h.backed⟩,post.present⟩

theorem high_modules {D : Addr → Prop} (edge : HighCert.Trace D J w e sig i b c o) :
    Frame RoleLoader.Area b.cpu.external c.cpu.external := by
  cases edge with
  | issue step =>
    obtain ⟨_,issued,svc⟩ := step.bus
    have f := issued.frame
    rw [(raised_fields (sig i) b).2.2.2.2.1] at f
    refine (f.mono ?_).trans (svc.frame.mono fun _ hp =>
      (Inputs.stable step.ready.cpu.world (.inr hp)).2)
    intro p hp
    unfold HighCert.Target HighCert.Writable Direct.Workspace HighCert.Dma
    unfold RoleLoader.Area at hp
    omega
  | enter ready trip =>
    have f := Nmi.enter_frame e (raiseSignal (sig i) b)
    rw [(raised_fields (sig i) b).2.2.2.2.1] at f
    exact (f.mono fun _ hp => (Inputs.stable ready.cpu.world (.inr hp)).1).trans
      (trip.enter.frame.mono fun _ hp => (Inputs.stable ready.cpu.world (.inr hp)).2)
  | @leave k a _ _ u r ready trip =>
    have f := trip.leave.frame
    have eq : (Nmi.restoreCpu e sig k a b).external.ram = b.cpu.external :=
      (raised_fields (sig (k+1)) b).2.2.2.2.1
    rw [eq] at f
    exact f.mono fun _ hp => (Inputs.stable ready.cpu.world (.inr hp)).2

theorem highPolicy :
    HighCert.Policy e sig (HighCert.Trace (fun _ => False) J w e sig) (fun _ => False)
      (fun _ c => Frame RoleLoader.Area b.cpu.external c.cpu.external) := by
  intro _ _ _ _ prior edge
  exact ⟨prior.trans (high_modules edge),fun _ _ hp => hp.2.elim⟩

theorem Linked.afterHigh (h : Linked w e b) (f : Frame RoleLoader.Area b.cpu.external c.cpu.external)
    (post : HighCert.Ready w e c) : Linked w e c := by
  refine ⟨post,?_⟩
  rintro p (old | area)
  · exact post.cpu.present p old
  · rw [f p area]
    exact h.present p (.inr area)

def Mixed (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  fun i b c o => Checked w e sig i b c o ∨ HighCert.Trace (fun _ => False) J w e sig i b c o

theorem Mixed.staging (h : Mixed J w e sig i b c o) :
    Console.StagingStep e (raiseSignal (sig i) b) c o :=
  h.elim Checked.staging HighCert.Trace.staging

def Joined (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) (Q : View → Prop)
    (c : PlatformState) : Prop :=
  Linked w e c ∧ Frame RoleLoader.Area b.cpu.external c.cpu.external ∧
    ∃ y, Q y ∧ Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external

theorem Joined.trans {R : View → Prop} (first : Joined w e a Q b)
    (last : Joined w e b R c) : Joined w e a R c :=
  ⟨last.1,first.2.1.trans last.2.1,last.2.2⟩

end Kernel.Proofs.Direct.LoaderBoundary
