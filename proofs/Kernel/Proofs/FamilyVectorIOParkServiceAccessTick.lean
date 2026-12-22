import Kernel.Proofs.ProcessRingsBodyCode
import Kernel.Proofs.FamilyVectorIOParkServiceAccessBase
import Kernel.Proofs.SysTransitionReadSlot0Access
import Kernel.Proofs.SysTransitionSlotEdgeGuard
import Kernel.Proofs.SysTransitionParkPhysical
import Kernel.Proofs.ScheduleRunParkService
import Kernel.Proofs.SysTransitionParkGuarded

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveAccess VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {n k j t : Nat} {a b c y : PlatformState} {i : Fin 16} {o : StepObs}
  {J : Addr → UInt8 → Prop} {R : Resume.Post} {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
  {first : Nat} {x : PlatformState} {D : Addr → Prop}

theorem CodeCheck.phys0
    (h : CodeCheck D J w e sig (WithRx (TameKc PhysKeep0 e sig)) k a c o) :
    CodeCheck D J w e sig (WithRx (TameKc PhysKeep e sig)) k a c o :=
  ⟨⟨h.1.1,⟨⟨StoresAvoid.phys0 h.1.2.1.1,h.1.2.1.2⟩,h.1.2.2⟩⟩,h.2⟩

theorem vecTicksPairedS0 (base : PlatformState)
    (path : Resume.PlanCost e sig
      (ReadRowCheck C PhysKeep0 J w e sig k b) n k b R)
    (hm : restricted w b.cpu.external)
    (root : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 b.cpu.CR3 = some v → v = 0)
    (hw : valid w) (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (fun t x y o =>
      ReadRowCheck C PhysKeep0 J w e sig k b t x y o ∧
        ParkPaired w e sig base t x y o) n k b (fun l c =>
      (Span e sig (ReadRowCheck C PhysKeep0 J w e sig k b) k b l c ∧
        k + n ≤ l ∧ R l c) ∧ restricted w c.cpu.external ∧ c.cpu.CR3 = b.cpu.CR3) := by
  have carried := costCarry
    (X := fun t a _ _ => BootPair.ModelReplay w e sig t a ∧ a.cpu.CR3 = b.cpu.CR3)
    (H := fun _ y => restricted w y.cpu.external ∧ y.cpu.CR3 = b.cpu.CR3) path.history ⟨hm,rfl⟩
    (fun _ chk cur => ⟨⟨chk.1.1.1.modelReplay cur.1,cur.2⟩,
      chk.1.1.1.retain cur.1,chk.1.1.1.kept.root.trans cur.2⟩)
  exact carried.map fun t a _ _ _ hit =>
    have c := CodeCheck.dropReadsX (CodeCheck.dropSlot (ReadRowCheck.body hit.1))
    ⟨hit.1,
    ⟨⟨⟨⟨c.1.1.1.priv.1,c.1.1.2,c.1.1.1.run,hit.2.1,.inl c.1.1.1.live.uart⟩,
      trap_guard_at c.1.1.1 (reads_service fun v act => root v (by
        rw [(Kept.raise a (sig t)).root,hit.2.2] at act
        exact act))⟩,
      NonRow.parkStep c.1.1.1 hw
        (fun p v mem hp => c.1.2.1.1 p v mem (NonRow.phys0 (NonRow.phys hp))) c.2 c.1.2.1.2 dma nic⟩,
      CodeCheck.paired c⟩⟩

theorem vecTicksAtPairedS0 (base : PlatformState) (hc : C)
    (path : Resume.PlanCost e sig
      (ReadRowCheck C PhysKeep0 J w e sig k b) n k b R)
    (hm : restricted w b.cpu.external) (hw : valid w)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (fun t x y o =>
      ReadRowCheck C PhysKeep0 J w e sig k b t x y o ∧
        ParkPaired w e sig base t x y o) n k b (fun l c =>
      (Span e sig (ReadRowCheck C PhysKeep0 J w e sig k b) k b l c ∧
        k + n ≤ l ∧ R l c) ∧ restricted w c.cpu.external) := by
  have carried := costCarry (X := fun t a _ _ => BootPair.ModelReplay w e sig t a)
    (H := fun _ y => restricted w y.cpu.external) path.history hm
    (fun _ chk cur => ⟨chk.1.1.1.modelReplay cur,chk.1.1.1.retain cur⟩)
  exact carried.map fun _ _ _ _ _ hit =>
    have c := CodeCheck.dropSlot (ReadRowCheck.body hit.1)
    ⟨hit.1,
    ⟨⟨⟨⟨c.1.1.1.priv.1,c.1.1.2,c.1.1.1.run,hit.2,.inl c.1.1.1.live.uart⟩,
      trap_guard_at c.1.1.1 (c.1.2.1.2 hc)⟩,
      NonRow.parkStep c.1.1.1 hw
        (fun p v mem hp => c.1.2.1.1.1 p v mem (NonRow.phys0 (NonRow.phys hp))) c.2 c.1.2.1.1.2 dma nic⟩,
      CodeCheck.paired c⟩⟩

def VecParkTickS0 (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Fin 16) (J : Addr → UInt8 → Prop) (j : Nat) (start : PlatformState) : Check :=
  fun k a c o => (ReadRowCheck (i ≠ 0) PhysKeep0 J w e sig j start k a c o ∧
    (i ≠ 0 → ReadsAt e sig k a)) ∧ RunGuardCold.StrongParkTick w e sig b k a c o

theorem vecStrongS0 {i : Fin 16} {m : Nat} {Q : Resume.Post}
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (hw : valid w) (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) (si : Schedule.roundSlot first n = i)
    (plan : Resume.PlanCost e sig (ReadRowCheck (i ≠ 0) PhysKeep0 J w e sig j a) m j a Q) :
    Resume.PlanCost e sig (VecParkTickS0 w e sig b i J j a) m j a (fun l c =>
      (Span e sig (HighCert.TrapSecure (fun _ => False) J w e sig) j a l c ∧
        (FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)) ∧ j + m ≤ l ∧ Q l c) := by
  subst si
  by_cases zero : Schedule.roundSlot first n = 0
  · have paired := vecTicksPairedS0 b plan h.facts.available (ParkHandler.serviceRoot h zero) hw dma nic
    refine (paired.map fun _ _ _ _ _ hit =>
      ⟨⟨hit.1,fun ne => (ne zero).elim⟩,ParkRich.tick hit.2.1,hit.2.2⟩).weaken ?_
    rintro l c ⟨⟨path,le,res⟩,_⟩
    exact ⟨⟨path.map fun _ _ _ _ _ hit => (CodeCheck.control hit).1,
      RunGuardCold.mxcsrSpan path fun hit => (CodeCheck.check (CodeCheck.dropReadsX (CodeCheck.dropSlot (ReadRowCheck.body hit)))).1.2⟩,le,res⟩
  · have paired := vecTicksAtPairedS0 b zero plan h.facts.available hw dma nic
    refine (paired.map fun _ _ _ _ _ hit =>
      ⟨⟨hit.1,fun _ => (CodeCheck.check (CodeCheck.dropSlot (ReadRowCheck.body hit.1))).1.2 zero⟩,
        ParkRich.tick hit.2.1,hit.2.2⟩).weaken ?_
    rintro l c ⟨⟨path,le,res⟩,_⟩
    exact ⟨⟨path.map fun _ _ _ _ _ hit => (CodeCheck.control hit).1,
      RunGuardCold.mxcsrSpan path fun hit => (CodeCheck.check (CodeCheck.dropReadsX (CodeCheck.dropSlot (ReadRowCheck.body hit)))).1.2⟩,le,res⟩

theorem trapSavedFrameRows (h : HighCert.TrapSecure D J w e sig k a c o) (hw : valid w)
    (avoid : StoresAvoid (NonRow PhysKeep0) e sig k a) : Frame (SavedFrame 0) a.cpu.external c.cpu.external := by
  have away : ∀ {q}, SavedFrame 0 q → NonRow PhysKeep0 q := by
    intro q h
    refine ⟨SavedFrame.phys0 h,fun row => ?_⟩
    have e0 : (Schedule.procTF 0).toNat = 0x20d410 := by simpa using Schedule.procTF_nat 0
    unfold SavedFrame Window at h
    rw [e0] at h
    have := row.bounds
    omega
  obtain ⟨_,ret',fr⟩ := RunService.cpu_frame h.replays (fun q v mem hq => avoid q v mem (away hq))
  refine fr.trans (device_frame_on h.edge ret' h.dma (trap_bar h) ?_)
  intro p hp
  have e0 : (Schedule.procTF 0).toNat = 0x20d410 := by simpa using Schedule.procTF_nat 0
  unfold SavedFrame Window at hp
  rw [e0] at hp
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem vecSlot0Blocked (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (blocked : Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j)
    (path : Span e sig (VecParkTickS0 w e sig b i J j a) j a t y) :
    CoveredPrefix e sig b t ∧ traceWith e sig b t = y ∧
      Transport.blockedRetry FsRun.lm pin (traceWith e sig b) t := by
  have hw := h.facts.boot.1
  refine path.fold (fun q z => CoveredPrefix e sig b q ∧ traceWith e sig b q = z ∧
      Transport.blockedRetry FsRun.lm pin (traceWith e sig b) q)
    ⟨h.facts.covered,h.facts.actual,blocked⟩ ?_
  rintro q v z obs ⟨old,atV,hit⟩ edge tick
  obtain ⟨next,atZ,_⟩ := edge.actual atV old
  have chk := CodeCheck.dropReadsX (CodeCheck.dropSlot (ReadRowCheck.body tick.1.1))
  have step := (CodeCheck.control chk).1
  refine ⟨next,atZ,blockedNext hit ?_ ?_ ?_ ?_⟩
  · rw [atV,atZ]
    exact (PipeEffects.frame hw step
      (fun p v mem hp => (CodeCheck.check chk).1.1 p v mem (NonRow.phys0 (NonRow.ofPassive hp)))).mono
      fun _ hp => .inl (.inr hp)
  · rw [atV,atZ]
    exact trapSavedFrameRows step hw (CodeCheck.check chk).1.1
  · rw [atV,atZ]
    exact step.kept.root
  · rw [atZ]
    exact step.priv.2

end Kernel.Proofs.Direct.SlotModel.SysTransition
