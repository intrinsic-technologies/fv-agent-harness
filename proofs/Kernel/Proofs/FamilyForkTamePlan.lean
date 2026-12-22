import Kernel.Proofs.FamilyForkTameCopy
import Kernel.Proofs.FamilyForkCopyPlan
import Kernel.Proofs.FamilyForkTameTracked
import Kernel.Proofs.AssemblyStrongKernel
import Kernel.Proofs.SysTransitionKernelPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false
fork_tame SlotModel.ProcessRun.CopySource.enter
end Kernel.Proofs.Direct.SlotModel.ForkTame

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun
open Direct.UserImage (journal)
open Kernel.Proofs.Direct.SlotModel.HighCert (FTrackK)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {D : Addr → Prop} {rs : Regs} {p c : Fin 16} {x : View}

def CopyDone (rs : Regs) (p c : Fin 16) (x v : View) : Prop :=
  ∃ y : View, (ForkImageInput rs p c y ∧ y.ram = copyRam x.ram) ∧ Direct.UserImage.Post p c y v

omit [Kernel.Proofs.NetworkConfig] in
theorem forkTame (hw : valid w) (a : CopySource rs p c x) (dz : c ≠ 0) :
    ∃ n, 3 ≤ n ∧ FTrackK w (p ≠ 0) D (journal c) n x (CopyDone rs p c x) := by
  have tree : UserState.Tree (copyRam x.ram) p := call_tree (call_frame _ _) a.tree
  obtain ⟨n,copy⟩ :=
    Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserImage.copy_image_fork
      (D := D) hw tree a.pre.diff dz
  refine ⟨3+n,by omega,(FTrackK.ofAvoid
    (Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.CopySource.enter a)).bind ?_⟩
  rintro y ⟨arg,eq⟩
  exact (copy y arg.call (by rw [eq]; exact Frame.refl _) (by rw [eq])).weaken
    fun v post => ⟨y,⟨arg,eq⟩,post⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

theorem pidKeep {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
    {a c : PlatformState} {o : StepObs} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    (h : HighCert.KernelSecure D J w e sig k a c o) (hw : valid w)
    (avoid : StoresAvoid (Window 0x20d1f4 4) e sig k a) :
    Frame (Window 0x20d1f4 4) a.cpu.external c.cpu.external := by
  obtain ⟨m,ret,fr⟩ := RunService.cpu_frame h.kernel.replays avoid
  refine fr.trans (device_frame_on h.kernel.edge ret h.kernel.trace.dma (trace_bar h.kernel.trace)
    fun p hp => ?_)
  unfold NicMemory
  rw [nic_addr hw]
  unfold Window at hp
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun
open Direct.UserImage (journal)
open Kernel.Proofs.Direct.SlotModel.HighCert (FTrackK)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {D : Addr → Prop} {rs : Regs} {p c : Fin 16} {x : View}

section Plan
open Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick StrongTick)
open Kernel.Proofs.Direct.SlotModel.HighCert (ForkKT LoggedCheck KernelPauseStep)
variable {e : PlatformEnv} {sig : SignalSchedule} {k : Nat} {model b : PlatformState}
  {t : Nat} {a d : PlatformState} {o : StepObs}

theorem pauseStores {i : Nat} {s z : PlatformState} {ob : StepObs}
    (h : KernelPauseStep w e sig i s z ob) (q : Addr) (v : UInt8)
    (mem : (q,v) ∈ storesAt e (raiseSignal (sig i) s)) : NmiFrameBytes awsInterruptProfile q := by
  obtain ⟨_,sl⟩ := h
  cases sl with
  | enter trip =>
    have hf := trip.trip.delivery.stores.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) mem)
    obtain ⟨j,hj,hp⟩ := List.mem_map.mp hf
    have bound := List.mem_range.mp hj
    change BitVec.ofNat 64 (0x1208fd8 + j) = q at hp
    rw [← hp,InterruptFrame.inside,addr_nat (by omega)]
    omega
  | leave trip =>
    rw [trip.trip.restore.stores] at mem
    exact (List.not_mem_nil mem).elim

omit [Kernel.Proofs.NetworkConfig] in
theorem forkKT_nmi {q : Addr} (hq : ForkKT q) : ¬ NmiFrameBytes awsInterruptProfile q := by
  rw [InterruptFrame.inside]
  rcases hq with ((role | files) | pid | passive) | mac | flag
  · have := Kernel.Proofs.Registry.role_below role
    omega
  · have := Kernel.Proofs.Registry.file_bounds files
    omega
  · unfold Window at pid
    omega
  · have := passive.zone
    omega
  · unfold Window at mac
    omega
  · unfold Window at flag
    omega

theorem pauseAvoid {i : Nat} {s z : PlatformState} {ob : StepObs}
    (h : KernelPauseStep w e sig i s z ob) : HighCert.StoresAvoid ForkKT e sig i s :=
  fun q v mem hq => forkKT_nmi hq (pauseStores h q v mem)

abbrev CopyLog (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (p c : Fin 16) : Check :=
  HighCert.ForkControl (p ≠ 0) e sig (HighCert.KernelCode.Checked (fun _ => False) (journal c) w e sig
    (LoggedCheck (p ≠ 0) ForkKT w e sig))

theorem parkAvoid (chk : CopyLog w e sig p c t a d o) :
    SysTransition.StoresAvoid SysTransition.ParkKeep e sig t a := by
  intro q v mem hq
  have avoid := chk.1.2.1.2
  rcases hq with ⟨j,rfl⟩ | mac | flag | role | ⟨r,pipe⟩
  · have hj := SysTransition.filter_nat j
    have hJ := chk.1.1.trace.journal mem (fun hw' => by have := hw'.bounds; omega)
      (by rw [InterruptFrame.inside]; omega)
    have lo := (c6iMetalLayout_slotBounds c).1
    unfold Direct.UserImage.journal PhysRange.contains at hJ
    omega
  · exact avoid q v mem (.inr (.inl mac))
  · exact avoid q v mem (.inr (.inr flag))
  · exact avoid q v mem (.inl (.inl (.inl role)))
  · have := SysTransition.pipe_nat r
    rcases pipe with pipe | pipe
    · unfold Window at pipe
      exact avoid q v mem (.inl (.inl (.inr (.inr ⟨by omega,by omega⟩))))
    · have := pipe.bounds
      exact avoid q v mem (.inl (.inl (.inr (.inr ⟨by omega,by omega⟩))))

theorem copyReads (chk : CopyLog w e sig p c t a d o) (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 p) :
    SysTransition.ReadsAt e sig t a := by
  by_cases hp : p = 0
  · intro v act ne
    exfalso
    apply ne
    have zero : c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig t) a).cpu.CR3 = some 0 := by
      rw [(raised_fields (sig t) a).2.2.2.2.2.2.2.1,root,hp]
      exact Direct.Schedule.active_slot 0
    exact (Option.some.inj (act.symm.trans zero))
  · exact chk.1.2.1.1.2 hp

def CopyTameTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (base : PlatformState)
    (p c : Fin 16) : Check := fun t a d o =>
  CopyLog w e sig p c t a d o ∧ BootPair.ModelReplay w e sig t a ∧ SysTransition.ReadsAt e sig t a ∧
    CheckedTick w e sig base t a d o ∧ StrongTick w e sig base t a d o ∧
    SysTransition.StoresAvoid SysTransition.ParkKeep e sig t a ∧
    SysTransition.StoresAvoid Kernel.Proofs.Registry.fileBytes e sig t a ∧
    Frame (Window 0x20d1f4 4) a.cpu.external d.cpu.external

theorem CopyTameTick.ofLog (hw : valid w) (chk : CopyLog w e sig p c t a d o)
    (rep : BootPair.ModelReplay w e sig t a)
    (reads : SysTransition.ReadsAt e sig t a) : CopyTameTick w e sig model p c t a d o :=
  ⟨chk,rep,reads,
    ⟨⟨chk.1.1.priv.1,chk.2.1,.live chk.1.2.1.1.1,rep,.inl chk.1.1.trace.quiet.2⟩,
      SysTransition.guard_at ⟨chk.1.1,chk.1.2.1.1.1⟩ reads⟩,
    StrongTick.secure ⟨chk.1.1,chk.1.2.1.1.1⟩ chk.2.1 rep reads
      (SysTransition.park_before (parkAvoid chk) chk.1.1.replays) (fun _ _ no _ => no.elim),
    parkAvoid chk,fun q v mem hq => chk.1.2.1.2 q v mem (.inl (.inl (.inr hq))),
    SysTransition.pidKeep ⟨chk.1.1,chk.1.2.1.1.1⟩ hw fun q v mem hq => chk.1.2.1.2 q v mem (.inl (.inr (.inl hq)))⟩

end Plan
end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
