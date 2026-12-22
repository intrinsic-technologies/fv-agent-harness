import Kernel.Proofs.HighCopyIngressAfterPhaseGuard
import Kernel.Proofs.BootContinuationSlotLoad
import Kernel.Proofs.NetRunRxPoll
import Kernel.Proofs.NetRunReadyStep
import Kernel.Proofs.FamilyForkTamePlan
import Kernel.Proofs.NanoTimeAssemblyTicks
import Kernel.Proofs.SysTransitionParkStores
import Kernel.Proofs.HighCopyIngressNetRxOffline
import Kernel.Proofs.AssemblyStrongDispatch
import Kernel.Proofs.AssemblyStrongFirst

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Rx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.RunService (cqBase)

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {h : Nat}

abbrev pollRead (h : Nat) : Form :=
  IngressFilter.read32 (bump (cqBase h)) 1 (.base 1 (.d32 0x1605000))

omit [Kernel.Proofs.NetworkConfig] in
theorem pollSiteAt (h : Nat) (D : Addr → Prop)
    (stable : ∀ j, j < 4 → D (bump (cqBase h) + bump j)) :
    HighCert.Site D 0x20970f (pollRead h) :=
  ⟨IngressFilter.read32_ok _ _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    IngressFilter.fetch_local _ _ _ _ _ fun j hj _ => stable j (by omega),
    ip20970f.bytes,
    by intro s t; rfl,IngressFilter.fetch_present _ _ _ _ _ _⟩

theorem pollGuard (ready : HighCert.Ready w e b) (reg : (view b).regs[1] = index h) :
    (pollRead h).guard (view b) := by
  change IngressFilter.Low b.cpu.external ((view b).ea (.base 1 (.d32 0x1605000)) 6)
    (bump (cqBase h)) 4
  exact ⟨pollAddress reg,(Ready.operand h).mono (fun _ hp => .inr (.inr (.inl hp))),
    fun j hj => ready.aperture _ ((Ready.operand h).byte j hj)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem loadGuard (reg : (view b).regs[1] = index h) : pollOp.guard (view b) := by
  change Inside FlowCert.Dma ((view b).ea (.base 1 (.d32 0x1605000)) 6) 4
  rw [pollAddress reg]
  simpa only [atZero] using entry h 0 4 (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem pollPublic (h : Nat) : Direct.HighCert.Public w (pollRead h) := by
  intro hw x m fr g
  have off : Inside (fun q => ¬ w.inPayload 3 q) (bump (cqBase h)) 4 := by
    apply (Ready.operand h).mono
    intro q dma
    change 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000 at dma
    rw [payload_iff hw]
    omega
  change IngressFilter.Low x.ram (x.ea (.base 1 (.d32 0x1605000)) 6) (bump (cqBase h)) 4 at g
  refine ⟨⟨g.eq,g.bounds,?_⟩,fun _ => ?_⟩
  · intro j hj
    change (peek m (bump (cqBase h) + BitVec.ofNat 64 j)).isSome = true
    rw [fr _ (off.byte j hj)]
    exact g.present j hj
  · simp only [pollRead,IngressFilter.read32,IngressFilter.fetch,View.put,fr.load (n := 32) off]

omit [Kernel.Proofs.NetworkConfig] in
theorem cq_low (h j : Nat) (hj : j < 16) : (bump (cqBase h) + bump j).toNat < 2^30 := by
  have bound : cqBase h + j < 2^64 := by unfold cqBase; omega
  have eq : bump (cqBase h) + bump j = BitVec.ofNat 64 (cqBase h + j) := by
    unfold bump
    exact (BitVec.ofNat_add (cqBase h) j).symm
  rw [eq,addr_nat bound]
  unfold cqBase
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem pollPrivate (h : Nat) (x : View) : SysTransition.PrivateLocal (pollRead h) x := by
  intro m fr g
  change IngressFilter.Low x.ram (x.ea (.base 1 (.d32 0x1605000)) 6) (bump (cqBase h)) 4 at g
  have off : ∀ j, j < 4 → ¬ Kernel.Spec.PageTable.privatePage.contains (bump (cqBase h) + bump j) :=
    fun j hj => SysTransition.low_private (cq_low h j (by omega))
  have rd := SysTransition.load_private (n := 32) off fr
  refine ⟨⟨g.eq,g.bounds,fun j hj => (fr _ (off j hj)) ▸ g.present j hj⟩,fun _ => ?_⟩
  simp only [pollRead,IngressFilter.read32,IngressFilter.fetch,View.put,rd]

end Kernel.Proofs.Direct.SlotModel.NetRun.Rx

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.NetRun.Rx (pollRead pollSiteAt pollGuard loadGuard pollPublic
  pollPrivate index)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {base b c : PlatformState} {k i h : Nat} {o : StepObs}

def SecureParts (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (base : PlatformState) : Check := fun k a c o =>
  ∃ (D : Addr → Prop) (J : Addr → UInt8 → Prop), HighCert.KernelSecure D J w e sig k a c o ∧
    BootPair.ModelReplay w e sig k a ∧ SysTransition.ReadsAt e sig k a ∧
    RunMac.BeforeStore e (raiseSignal (sig k) a) ∧ RunIngress.CopyRead w e sig base k D

theorem SecureParts.strong (hit : SecureParts w e sig base k b c o) (ctrl : RunControl b) :
    Assembly.Slice.StrongTick w e sig base k b c o := by
  obtain ⟨_,_,sec,model,reads,before,copy⟩ := hit
  exact Assembly.Slice.StrongTick.secure sec ctrl model reads before copy

omit [Kernel.Proofs.NetworkConfig] in
theorem nmi_park {q : Addr} (hq : SysTransition.ParkKeep q)
    (nmi : NmiFrameBytes awsInterruptProfile q) : False := by
  rw [InterruptFrame.inside] at nmi
  obtain ⟨n1,n2⟩ := nmi
  rcases SysTransition.ParkKeep.nat hq with ⟨lo,hi⟩ | ⟨lo,hi⟩ | ⟨r,hr,⟨lo,hi⟩ | ⟨lo,hi⟩⟩ | ⟨lo,hi⟩ <;> omega

theorem SecureParts.pause (p : HighCert.KernelPauseStep w e sig k b c o) :
    SecureParts w e sig base k b c o := by
  have tr : HighCert.KernelTrace (fun _ => False) (fun _ _ => False) w e sig k b c o := .pause p
  refine ⟨fun _ => False,fun _ _ => False,⟨tr,p.slot.live⟩,p.slot.modelReplay,
    SysTransition.pause_reads p,?_,fun _ _ no _ => no.elim⟩
  exact SysTransition.park_before
    (fun q v mem hq => nmi_park hq (ProcessRun.Family.pauseStores p q v mem)) tr.replays

theorem pollWitness (s : NetRun.Sampled w e sig 0x20970f (pollRead h) k b c o)
    (seg : Segments b) :
    HighCert.Witness (RunIngress.phaseSel h) (fun _ _ => False) w e sig k b c o (view b)
      0x20970f (pollRead h) :=
  ⟨s.ready,seg,s.clear,.memory (pollSiteAt h _ fun j hj => ⟨j,hj,rfl⟩) (by
      intro q p v mem
      rw [s.none] at mem
      exact (List.not_mem_nil mem).elim),
    s.ip,.refl _,s.guard,s.bus⟩

theorem pollParts (s : NetRun.Sampled w e sig 0x20970f (pollRead h) k b c o)
    (seg : Segments b) (reg : (view b).regs[1] = index h) :
    SecureParts w e sig base k b c o := by
  have wit := pollWitness s seg
  have site := pollSiteAt h (RunIngress.phaseSel h) fun j hj => ⟨j,hj,rfl⟩
  have tr : HighCert.KernelTrace (RunIngress.phaseSel h) (fun _ _ => False) w e sig k b c o :=
    .issue wit
  refine ⟨RunIngress.phaseSel h,fun _ _ => False,
    ⟨tr,wit.live (fun _ _ f => f.elim) ((pollPublic h).atView site.stable)⟩,
    BootPair.ModelReplay.rxPoll s.ready.toReady s.clear s.ready.aperture s.ip (loadGuard reg),
    SysTransition.readsMemory wit site (fun _ _ _ => pollPrivate h _),?_,
    RunIngress.phaseCopyRead h⟩
  exact SysTransition.park_before (fun q v mem _ => by
    rw [s.stores] at mem
    exact (List.not_mem_nil mem).elim) s.replays

end Kernel.Proofs.Direct.SlotModel.NetRow
