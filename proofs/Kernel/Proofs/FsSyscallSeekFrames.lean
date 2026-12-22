import Kernel.Proofs.FsSyscallSeekPlan
import Kernel.Proofs.FsSyscallCloseFrames

namespace Kernel.Proofs.Direct.SlotModel.SysSeek
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall GuardBytes)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (OutsideTable)
open Kernel.Proofs.Direct.Schedule (procTF_nat OutsideTF)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat field_workspace)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def SeekKeep (i : Fin 16) (p : Addr) : Prop :=
  Inputs p ∧ OutsideCall i p ∧ (p.toNat < 0x211d60 ∨ 0x212960 ≤ p.toNat)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a d : PlatformState} {i v : Fin 16} {ip : Addr} {j k l : Nat} {p : Addr}

theorem seek_low (inp : Inputs p) (out : OutsideCall i p) (_off : OutsideTable i p)
    (low : p.toNat < 0x211d60) : SeekKeep i p :=
  ⟨inp,out,.inl low⟩

theorem seek_high (inp : Inputs p) (out : OutsideCall i p) (high : 0x123ff18 ≤ p.toNat) :
    SeekKeep i p :=
  ⟨inp,out,.inr (by omega)⟩

theorem seek_mid (inp : Inputs p) (out : OutsideCall i p) (lo : 0x629300 ≤ p.toNat)
    (_hi : p.toNat + 56 < 0x123ff18) : SeekKeep i p :=
  ⟨inp,out,.inr (by omega)⟩

variable [Kernel.Proofs.NetworkConfig]

theorem SeekRun.keep (h : SeekRun w e sig b j i ip k a l d) :
    Frame (SeekKeep i) (traceWith e sig b j).cpu.external d.cpu.external := by
  obtain ⟨_,_,x,_,_,_,_,_,_,_,_,_,_,_,_,done⟩ := h.route
  have fr1 : Frame (SeekKeep i) (traceWith e sig b j).cpu.external (view a).ram :=
    h.entry.frame.mono fun _ hp => hp.1
  have fr2 : Frame (SeekKeep i) (view a).ram
      ((choose x.ram i x.regs[6] x.regs[2] x.regs[1]).update (view a).ram) :=
    (Decision.outside _ _).mono fun _ hp => hp.2.2
  have fr3 : Frame (SeekKeep i)
      ((choose x.ram i x.regs[6] x.regs[2] x.regs[1]).update (view a).ram) (view d).ram :=
    done.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩
  exact fr1.trans (fr2.trans fr3)

theorem SeekRun.guards (h : SeekRun w e sig b j i ip k a l d) :
    Frame GuardBytes (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.keep.mono
  intro p hp
  have := i.isLt
  refine seek_low hp.input (hp.outside i) ?_ ?_
  · unfold OutsideTable
    rcases hp with cur | ⟨q,field⟩
    · unfold Window at cur; omega
    · unfold Window at field
      have := q.isLt
      by_cases lt : q.val ≤ i.val <;> omega
  · rcases hp with cur | ⟨q,field⟩
    · unfold Window at cur; omega
    · unfold Window at field
      have := q.isLt
      omega

theorem SeekRun.driver (h : SeekRun w e sig b j i ip k a l d) :
    Frame RunService.DriverWord (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.keep.mono
  intro p hp
  have rg := hp.range
  refine seek_mid hp.input ?_ (by omega) (by omega)
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem SeekRun.tables (h : SeekRun w e sig b j i ip k a l d) :
    Frame BootPT.area (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.keep.mono
  intro p hp
  have rg := hp
  unfold BootPT.area at rg
  refine seek_high (Direct.Inputs.tables hp) ?_ (by omega)
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem SeekRun.fx (h : SeekRun w e sig b j i ip k a l d) (v : Fin 16) :
    Frame (FxState.Save.region v) (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.keep.mono
  intro p hp
  unfold FxState.Save.region Window at hp
  rw [FxState.slot_nat] at hp
  have := i.isLt
  have := v.isLt
  refine seek_low (Workspace.input (.inl ⟨by omega,by omega⟩)) ?_ ?_ (by omega)
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases lt : i.val ≤ v.val <;> omega
  · unfold OutsideTable
    by_cases lt : v.val ≤ i.val <;> omega

theorem SeekRun.word (h : SeekRun w e sig b j i ip k a l d) (v : Fin 16) {off n : Nat}
    (lo : 688 ≤ off) (hi : off + n ≤ 776) :
    Frame (Window (fieldAddr v off).toNat n) (traceWith e sig b j).cpu.external d.cpu.external := by
  have rd := field_workspace v (off := off) (n := n) (by omega)
  apply h.keep.mono
  intro p hp
  have inp : Inputs p := .inl (rd.2.2 p hp.1 hp.2)
  have := i.isLt
  have := v.isLt
  unfold Window at hp
  rw [field_nat v (by omega : off ≤ 912)] at hp
  refine seek_low inp ?_ ?_ (by omega)
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases lt : i.val ≤ v.val <;> omega
  · unfold OutsideTable
    by_cases lt : v.val ≤ i.val <;> omega

theorem SeekRun.held (h : SeekRun w e sig b j i ip k a l d) (ne : v ≠ i) :
    Frame (Schedule.HeldBytes v) (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.keep.mono
  intro p hp
  have inp := hp.input
  have different : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have := i.isLt
  have := v.isLt
  rcases hp with pt | win
  · unfold BootPT.area at pt
    refine seek_high inp ?_ (by omega)
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · unfold Window at win
    rw [procTF_nat] at win
    refine seek_low inp ?_ ?_ (by omega)
    · unfold OutsideCall OutsideTF Window
      rw [procTF_nat]
      omega
    · unfold OutsideTable
      by_cases lt : v.val ≤ i.val <;> omega

theorem SeekRun.control (h : SeekRun w e sig b j i ip k a l d) (v : Fin 16) (off : Nat)
    (word : off = 728 ∨ off = 736) :
    memLoad d.cpu.external (fieldAddr v off) 64 =
      memLoad (traceWith e sig b j).cpu.external (fieldAddr v off) 64 := by
  have rd := field_workspace v (off := off) (n := 8) (by omega)
  apply (h.word v (off := off) (n := 8) (by omega) (by omega)).load
  exact ⟨rd.1,rd.2.1,fun p lo hi => ⟨lo,hi⟩⟩

theorem SeekRun.owner (h : SeekRun w e sig b j i ip k a l d) :
    Schedule.owner d.cpu.external = Schedule.owner (traceWith e sig b j).cpu.external := by
  apply h.keep.load (n := 32)
  refine ⟨SlotModel.fpuOwner.1,SlotModel.fpuOwner.2.1,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at lo hi
  have := i.isLt
  refine seek_low (SlotModel.fpuOwner.2.2 p lo hi).input ?_ ?_ (by omega)
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · unfold OutsideTable
    omega

theorem SeekRun.mode (h : SeekRun w e sig b j i ip k a l d) (u : Fin 16) :
    memLoad d.cpu.external (Schedule.modeAddr u) 32 =
      memLoad (traceWith e sig b j).cpu.external (Schedule.modeAddr u) 32 := by
  apply h.keep.load
  have rd := Schedule.mode_inside u
  refine ⟨rd.1,rd.2.1,?_⟩
  intro p lo hi
  have := i.isLt
  have := u.isLt
  have inp := (rd.2.2 p lo hi).input
  rw [Schedule.mode_nat] at lo hi
  refine seek_low inp ?_ ?_ (by omega)
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases same : u.val = i.val <;> omega
  · unfold OutsideTable
    by_cases lt : u.val ≤ i.val <;> omega

theorem SeekRun.peers (h : SeekRun w e sig b j i ip k a l d)
    (old : Assembly.Slice.PeerState i (traceWith e sig b j)) : Assembly.Slice.PeerState i d := by
  refine old.transfer (h.owner.trans old.owned) ((h.mode i).trans old.mode)
    ⟨(h.control i 728 (.inl rfl)).trans old.active.root,?_,old.active.fx.frame (h.fx i)⟩ ?_
  · rw [h.control i 736 (.inr rfl)]
    exact old.active.fsLow
  · intro v ne
    exact ⟨h.held ne,h.fx v,fun off word => h.control v off word⟩

end Kernel.Proofs.Direct.SlotModel.SysSeek
