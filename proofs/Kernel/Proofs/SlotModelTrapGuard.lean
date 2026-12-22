import Kernel.Proofs.SlotModelRequest
import Kernel.Proofs.SlotModelTrapSelected
import Kernel.Proofs.LoaderBoundaryProtected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Trap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j n : Nat}
  {a b c : PlatformState} {o : StepObs} {P : Addr → Prop} {x : View} {Q : View → Prop}
  {i : Fin 16} {t : BusCpu} {eff : Effect}

def Guarded (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Checked w e sig k a c o ∧ RunMac.BeforeStore e (raiseSignal (sig k) a) ∧
    Frame P a.cpu.external c.cpu.external

theorem Guarded.path (path : Span e sig (Guarded P w e sig) k a j c) :
    Span e sig (Checked w e sig) k a j c :=
  path.map fun _ _ _ _ _ h => h.1

theorem Guarded.frame (path : Span e sig (Guarded P w e sig) k a j c) :
    Frame P a.cpu.external c.cpu.external :=
  path.fold (fun _ b => Frame P a.cpu.external b.cpu.external) (.refl _)
    fun _ _ _ _ old _ step => old.trans step.2.2

omit [Kernel.Proofs.NetworkConfig] in
theorem Issued.guarded (h : Issued e (raiseSignal (sig k) a) t eff)
    (svc : Nmi.LiveServiced w e (raiseSignal (sig k) a) t c o)
    (stable : ∀ p, P p → Resume.StableByte w p)
    (safe : Avoids P eff.write.journal) :
    RunMac.BeforeStore e (raiseSignal (sig k) a) ∧ Frame P a.cpu.external c.cpu.external := by
  refine ⟨⟨h.replays,?_,?_⟩,?_⟩
  · rw [h.log]
    exact fun i v mem => Workspace.code (MacLog.cfg_imm i) (h.allowed.dest mem)
  · rw [h.log]
    exact RunMac.Skip.ofWindows safe.1
  · have mem := h.ram
    rw [(raised_fields (sig k) a).2.2.2.2.1] at mem
    have tail := svc.frame
    rw [mem] at tail
    exact (SysTransition.journalFrame _ safe.2).trans (tail.mono fun p hp => (stable p hp).2)

theorem Interruption.guarded (h : Interruption w e sig k a c o)
    (stable : ∀ p, P p → Resume.StableByte w p) : Guarded P w e sig k a c o := by
  refine ⟨.inl h,.high h.replays ?_,h.stable.mono stable⟩
  intro p v mem
  cases h with
  | enter pause =>
    have hit := perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
      (by decide) (by decide) pause.trip.delivery.stores p v mem
    rw [InterruptFrame.inside] at hit
    omega
  | leave pause =>
    rw [pause.trip.restore.stores] at mem
    contradiction

theorem Interruption.beforeStore (h : Interruption w e sig k a c o) :
    RunMac.BeforeStore e (raiseSignal (sig k) a) :=
  (h.guarded (P := Resume.StableByte w) fun _ hp => hp).2.1

omit [Kernel.Proofs.NetworkConfig] in
theorem Issued.beforeStore (h : Issued e a t eff) (safe : NicExec.SafeJournal eff.write.journal) :
    RunMac.BeforeStore e a := by
  refine ⟨h.replays,?_,?_⟩
  · rw [h.log]
    exact fun i v mem => Workspace.code (MacLog.cfg_imm i) (h.allowed.dest mem)
  · rw [h.log]
    exact RunMac.Skip.ofWindows safe

def GuardCursor (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Ready w e b ∧ UserRun.TrapBacked b.cpu.external ∧ Segments b ∧
    Kept a b ∧ DataKept a b ∧ Caches a b ∧
    ∃ x, AvoidCert P SlotModel.Site n x Q ∧ Direct.Matches x (view b)

theorem guardNormal (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.Normal e sig (Guarded P w e sig) (Resume.Eligible sig) (GuardCursor P w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,back,seg,keep,data,cache,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.stable mt guard
    obtain ⟨c,o,edge,ret,post,after,res,carry⟩ :=
      ordinary (op := op) h back clear (atSite.symm ▸ Site.ofSlot site) guard'
    obtain ⟨t,issue,svc⟩ := ret.bus
    rw [eq] at issue res
    refine ⟨n,c,o,rfl,edge,⟨.inr ⟨op,ret⟩,issue.guarded svc stable (safe _)⟩,
      ⟨post,after,ret.segments seg,keep.trans ret.kept,data.trans ret.data,cache.trans ret.caches,
        _,cont _,(mt.apply _).trans res.ordinary⟩,carry⟩

abbrev ProtectedStep := Guarded SlotModel.LoaderBoundary.Protected

end Kernel.Proofs.Direct.SlotModel.Trap
