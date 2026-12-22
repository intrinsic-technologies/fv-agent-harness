import Kernel.Proofs.RunMacStart
import Kernel.Proofs.UserAccessHoles
import Kernel.Proofs.RoleLoaderBoot
import Kernel.Proofs.IngressRunCold

namespace Kernel.Proofs.Direct.RunCold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions MacLog RunMac

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k n : Nat} {o : StepObs} {t : BusCpu}

theorem cpuFrame (log : Log e a) (bus : BusStep e a t) :
    Frame (fun p => ¬ LocalStore p) a.cpu.external t.external.ram := by
  obtain ⟨m,ret,journal⟩ := log.replay
  have eq := Option.some.inj (bus.ram.symm.trans ret)
  intro p hp
  have empty : select (storesAt e a) p = [] :=
    select.empty.mpr (fun _ mem => hp (log.bound _ _ mem))
  unfold Journal at journal
  rw [eq,journal,read_replay,empty]
  rfl

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem serviceFrame (log : Log e (raiseSignal (sig k) a)) (hw : valid w)
    (pre : Service.Cold w a) (edge : Edge e sig k a c o) :
    Frame (fun p => ¬ LocalStore p) a.cpu.external c.cpu.external := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
  have ready := pre.raise (sig k)
  have idle := Service.idle (e := e) (t := t) ready (ready.support (log.device hw bus))
  rw [idle.ram,← (raised_fields (sig k) a).2.2.2.2.1]
  exact cpuFrame log bus

theorem retained (hb : Booted pin w e b) (path : Span e sig (Nmi.Tracked w e sig) 0 b n c) :
    Frame (fun p => ¬ LocalStore p) b.cpu.external c.cpu.external := by
  refine (path.fold (fun _ x => Service.Cold w x ∧
    Frame (fun p => ¬ LocalStore p) b.cpu.external x.cpu.external)
    ⟨Service.boot hb,Frame.refl _⟩ ?_).2
  intro k x y obs prev edge h
  have log := RunMac.cold hb.2.1 h
  exact ⟨log.preserve hb.1 prev.1 edge,prev.2.trans (serviceFrame log hb.1 prev.1 edge)⟩

theorem dma (hb : Booted pin w e b) (atC : ColdPhase.At w e sig b n c) :
    RunIngress.Cold.At w e sig b n c := by
  refine ⟨atC,(retained hb atC.path).mono ?_⟩
  intro p hp hit
  rcases hit with ws | intr
  · exact Workspace.device (w := w) hb.1 (.inl hp) ws
  · exact InterruptFrame.off_nic (w := w) hb.1 intr (.inl hp)

theorem roles (hb : Booted pin w e b) (atC : ColdPhase.At w e sig b n c) :
    Frame RoleLoader.Area b.cpu.external c.cpu.external := by
  apply (retained hb atC.path).mono
  intro p hp
  unfold LocalStore Workspace
  rw [InterruptFrame.inside]
  unfold RoleLoader.Area at hp
  omega

theorem image (hb : Booted pin w e b) (atC : ColdPhase.At w e sig b n c)
    (r : RoleLoader.Role) : RoleLoader.Image w r c.cpu.external :=
  (RoleLoader.boot_modules hb r).frame ((roles hb atC).mono (RoleLoader.region_area r))

theorem holes (hb : Booted pin w e b) (exit : Paging.Exit w e sig b n) :
    UserAccess.Holes (traceWith e sig b n).cpu.external := by
  obtain ⟨_,_,_,clock,done⟩ := exit.2.2.2.result
  have prior := (UserAccess.Holes.boot hb).frame (clock.frame.mono (by
    intro p hp
    refine ⟨hp.inputs,?_⟩
    unfold UserAccess.hole at hp
    unfold Rng.Untouched Rng.OutsideStack Rng.OutsideState Clock.intact Window
    omega))
  apply prior.frame
  apply done.frame.mono
  intro p hp
  refine ⟨hp.inputs,⟨?_,?_⟩,?_,hp.2.2.2⟩
  · unfold UserAccess.hole at hp
    unfold Window
    omega
  · intro i _ h
    have lo := (BootPT.slot_bounds i).1
    unfold SlotInit.pages Window at h
    exact (Nat.not_le.mpr hp.2.1) (Nat.le_trans (by omega) h.1)
  · unfold UserAccess.hole at hp
    unfold Window
    omega

end Kernel.Proofs.Direct.RunCold
