import Kernel.Proofs.NicBarPayloadLoad
import Kernel.Proofs.NicBarControlRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {d : Ena.Device} {m : Ram} {h : Nat} {up : Bool}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y z : PlatformState} {i j k : Nat} {pc : Addr} {op : Form} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem EventRing.owner (r : EventRing d m h up) :
    (ramReadByte m (eventDst h + 4)).toNat % 2 = eventPhase h ↔ h < d.ctrl.produced := by
  constructor
  · intro phase
    apply Nat.lt_of_not_ge
    intro absent
    obtain ⟨v,atV,other⟩ := r.free h absent (by omega)
    rw [eventAddr.dst] at atV
    have sample : ramReadByte m (eventDst h + 4) = v := by
      change (peek m (eventDst h + BitVec.ofNat 64 4)).getD 0 = _
      rw [atV]
      rfl
    exact other (sample ▸ phase)
  · intro used
    obtain ⟨ev,item,_⟩ := r.pop used
    rw [item.flags,eventOwner.phase]

omit [Kernel.Proofs.NetworkConfig] in
private theorem lowOwner (v : UInt8) : (v &&& 1).toNat = v.toNat % 2 := by
  have eq : (v &&& 1).toBitVec = (v.toBitVec.setWidth 1).setWidth 8 := by
    change v.toBitVec &&& 1 = _
    bv_kernel
  change (v &&& 1).toBitVec.toNat = _
  rw [eq,BitVec.toNat_setWidth,BitVec.toNat_setWidth]
  change v.toNat % 2 % 256 = _
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem EventRing.empty (r : EventRing d m h up) :
    ramReadByte m (eventDst h + 4) &&& 1 = (h/16%2).toUInt8 ↔ d.ctrl.produced = h := by
  have owner := r.owner
  have used := r.used
  unfold eventPhase at owner
  rw [← UInt8.toNat_inj,lowOwner]
  change (ramReadByte m (eventDst h + 4)).toNat % 2 = h/16%2%256 ↔ _
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem ControlRun.slot (run : ControlRun h up e sig i x j y)
    (used : h < x.nic.dev.ctrl.produced) :
    h < y.nic.dev.ctrl.produced ∧ Frame (eventSlot h) x.cpu.external y.cpu.external := by
  refine run.path.fold (fun _ z => h < z.nic.dev.ctrl.produced ∧
    Frame (eventSlot h) x.cpu.external z.cpu.external) ⟨used,.refl _⟩ ?_
  rintro k a c obs ⟨lt,mem⟩ _ step
  have ring := step.state.ring
  exact ⟨Nat.lt_of_lt_of_le lt step.trace.bounds.1,
    mem.trans (step.trace.saved lt (Nat.le_trans ring.paid ring.room))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ControlRun.header (run : ControlRun h up e sig i x j y) (state : EventState h up x)
    (used : h < x.nic.dev.ctrl.produced) :
    ramReadByte y.cpu.external (eventDst h + 4) = ramReadByte x.cpu.external (eventDst h + 4) ∧
    ramReadU16 y.cpu.external (eventDst h) = ramReadU16 x.cpu.external (eventDst h) := by
  obtain ⟨ev,item,_⟩ := state.ring.pop used
  have saved := item.frame (run.slot used).2
  exact ⟨saved.flags.trans item.flags.symm,UInt16.toNat_inj.mp (saved.group.trans item.group.symm)⟩

theorem EventState.load (state : EventState h up x)
    (result : NicAdmin.LoadResult w e sig pc op i x j y) :
    ControlRun h up e sig i x j y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits := by
  obtain ⟨t,a,obs,rfl,path,_,_,step⟩ := result.last
  obtain ⟨early,paid⟩ := state.throughQuiet (w := w) (path.map fun _ _ _ _ _ pause => pause.quiet)
  obtain ⟨next,kept⟩ := early.state.quiet step.edge step.retired step.tracked.quiet.2.2 (.refl _)
  exact ⟨early.next step.edge next,kept.trans paid⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem EventState.nonlink (state : EventState h up x) (used : h < x.nic.dev.ctrl.produced)
    (other : ramReadU16 x.cpu.external (eventDst h) ≠ 0) : EventState (h+1) up x := by
  obtain ⟨ev,item,tail⟩ := state.ring.pop used
  have ne : field ev 0 2 ≠ 0 :=
    fun zero => other (UInt16.toNat_inj.mp (item.group.trans zero))
  have same : eventLink ev up = up := by simp only [eventLink,beq_iff_eq,ne,ite_false]
  rw [same] at tail
  exact ⟨state.dma,state.idle,tail,state.aenq,state.programmed⟩

open EntryRestore.Nic.Link (bit)

theorem EventState.masked (state : EventState h up x)
    (load : NicAdmin.LoadWitness w e sig pc payloadOp k x z o)
    (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[7].toNat = 64 * (h%16))
    (used : h < x.nic.dev.ctrl.produced)
    (group : ramReadU16 x.cpu.external (eventDst h) = 0) :
    EventState (h+1) (decide (bit z.cpu.GPR = 1)) x := by
  obtain ⟨ev,item,tail⟩ := state.ring.pop used
  have zero : field ev 0 2 = 0 := item.group.symm.trans (congrArg UInt16.toNat group)
  have value : eventLink ev up = decide (bit z.cpu.GPR = 1) := by
    rw [eventLink,zero,ite_eq_left (by decide)]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,← item.dataBit,payloadBit load base index]
    exact (UInt32.toBitVec_inj (a := _) (b := 1)).symm
  rw [value] at tail
  exact ⟨state.dma,state.idle,tail,state.aenq,state.programmed⟩

theorem EventState.payload (state : EventState h up x)
    (load : NicAdmin.LoadWitness w e sig pc payloadOp k x z o)
    (base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase)
    (index : x.cpu.GPR[7].toNat = 64 * (h%16))
    (used : h < x.nic.dev.ctrl.produced)
    (group : ramReadU16 x.cpu.external (eventDst h) = 0)
    (path : Span e sig (NicExec.Guarded w e sig) (k+1) z j y) :
    ControlRun (h+1) (decide (bit z.cpu.GPR = 1)) e sig k x j y ∧
      y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits := by
  have start := state.masked load base index used group
  have cpu : ControlQuiet e sig k x z o := ⟨load.tracked.quiet.2.2,_,load.retired,fun _ => .refl _⟩
  exact start.through ((Span.snoc (.zero _ _) load.edge cpu).trans
    (path.map fun _ _ _ _ _ step => .ofQuiet step.1))

end Kernel.Proofs.Direct.NicBar
