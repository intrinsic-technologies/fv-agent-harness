import Kernel.Proofs.FsSyscallCloseAnswer

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall GuardBytes)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (OutsideTable Room fixed_low fixed_high)
open Kernel.Proofs.Direct.Schedule (procTF_nat OutsideTF)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat field_workspace)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def Dup2Keep (i : Fin 16) (p : Addr) : Prop :=
  Inputs p ∧ OutsideCall i p ∧ FsRecovery.Close.Fixed i 0x123ff18 96 p

theorem room96 : Room 0x123ff18 96 := by unfold Room; decide

variable {i v : Fin 16} {p : Addr} {m n : Ram}

theorem dup2Keep_low (inp : Inputs p) (out : OutsideCall i p) (off : OutsideTable i p)
    (low : p.toNat < 0x211d60) : Dup2Keep i p :=
  ⟨inp,out,fixed_low room96 off low⟩

theorem dup2Keep_high (inp : Inputs p) (out : OutsideCall i p) (high : 0x123ff18 ≤ p.toNat) :
    Dup2Keep i p :=
  ⟨inp,out,fixed_high room96 (by have : (0x123ff18 : Addr).toNat = 0x123ff18 := rfl; omega)⟩

theorem dup2Keep_mid (inp : Inputs p) (out : OutsideCall i p) (lo : 0x629300 ≤ p.toNat)
    (hi : p.toNat + 96 < 0x123ff18) : Dup2Keep i p := by
  have := i.isLt
  have s : (0x123ff18 : Addr).toNat = 0x123ff18 := rfl
  exact ⟨inp,out,⟨.inl (by omega),.inr (by omega),
    fun q => .inr (by have := q.isLt; omega),.inr lo,fun q => .inr (by have := q.isLt; omega)⟩⟩

theorem Dup2Keep.guards (fr : Frame (Dup2Keep i) m n) : Frame GuardBytes m n := by
  apply fr.mono
  intro p hp
  have := i.isLt
  refine dup2Keep_low hp.input (hp.outside i) ?_ ?_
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

theorem Dup2Keep.driver (fr : Frame (Dup2Keep i) m n) : Frame RunService.DriverWord m n := by
  apply fr.mono
  intro p hp
  have rg := hp.range
  refine dup2Keep_mid hp.input ?_ (by omega) (by omega)
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem Dup2Keep.tables (fr : Frame (Dup2Keep i) m n) : Frame BootPT.area m n := by
  apply fr.mono
  intro p hp
  have rg := hp
  unfold BootPT.area at rg
  refine dup2Keep_high (Direct.Inputs.tables hp) ?_ (by omega)
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem Dup2Keep.fx (fr : Frame (Dup2Keep i) m n) (v : Fin 16) : Frame (FxState.Save.region v) m n := by
  apply fr.mono
  intro p hp
  unfold FxState.Save.region Window at hp
  rw [FxState.slot_nat] at hp
  have := i.isLt
  have := v.isLt
  refine dup2Keep_low (Workspace.input (.inl ⟨by omega,by omega⟩)) ?_ ?_ (by omega)
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases lt : i.val ≤ v.val <;> omega
  · unfold OutsideTable
    by_cases lt : v.val ≤ i.val <;> omega

theorem Dup2Keep.word (fr : Frame (Dup2Keep i) m n) (v : Fin 16) {off k : Nat}
    (lo : 688 ≤ off) (hi : off + k ≤ 776) : Frame (Window (fieldAddr v off).toNat k) m n := by
  have rd := field_workspace v (off := off) (n := k) (by omega)
  apply fr.mono
  intro p hp
  have inp : Inputs p := .inl (rd.2.2 p hp.1 hp.2)
  have := i.isLt
  have := v.isLt
  unfold Window at hp
  rw [field_nat v (by omega : off ≤ 912)] at hp
  refine dup2Keep_low inp ?_ ?_ (by omega)
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases lt : i.val ≤ v.val <;> omega
  · unfold OutsideTable
    by_cases lt : v.val ≤ i.val <;> omega

theorem Dup2Keep.held (fr : Frame (Dup2Keep i) m n) (ne : v ≠ i) : Frame (Schedule.HeldBytes v) m n := by
  apply fr.mono
  intro p hp
  have inp := hp.input
  have different : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have := i.isLt
  have := v.isLt
  rcases hp with pt | win
  · unfold BootPT.area at pt
    refine dup2Keep_high inp ?_ (by omega)
    unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · unfold Window at win
    rw [procTF_nat] at win
    refine dup2Keep_low inp ?_ ?_ (by omega)
    · unfold OutsideCall OutsideTF Window
      rw [procTF_nat]
      omega
    · unfold OutsideTable
      by_cases lt : v.val ≤ i.val <;> omega

theorem Dup2Keep.control (fr : Frame (Dup2Keep i) m n) (v : Fin 16) (off : Nat)
    (word : off = 728 ∨ off = 736) :
    memLoad n (fieldAddr v off) 64 = memLoad m (fieldAddr v off) 64 := by
  have rd := field_workspace v (off := off) (n := 8) (by omega)
  apply (Dup2Keep.word fr v (off := off) (k := 8) (by omega) (by omega)).load
  exact ⟨rd.1,rd.2.1,fun p lo hi => ⟨lo,hi⟩⟩

theorem Dup2Keep.owner (fr : Frame (Dup2Keep i) m n) : Schedule.owner n = Schedule.owner m := by
  apply fr.load (n := 32)
  refine ⟨SlotModel.fpuOwner.1,SlotModel.fpuOwner.2.1,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at lo hi
  have := i.isLt
  refine dup2Keep_low (SlotModel.fpuOwner.2.2 p lo hi).input ?_ ?_ (by omega)
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    omega
  · unfold OutsideTable
    omega

theorem Dup2Keep.mode (fr : Frame (Dup2Keep i) m n) (u : Fin 16) :
    memLoad n (Schedule.modeAddr u) 32 = memLoad m (Schedule.modeAddr u) 32 := by
  apply fr.load
  have rd := Schedule.mode_inside u
  refine ⟨rd.1,rd.2.1,?_⟩
  intro p lo hi
  have := i.isLt
  have := u.isLt
  have inp := (rd.2.2 p lo hi).input
  rw [Schedule.mode_nat] at lo hi
  refine dup2Keep_low inp ?_ ?_ (by omega)
  · unfold OutsideCall OutsideTF Window
    rw [procTF_nat]
    by_cases same : u.val = i.val <;> omega
  · unfold OutsideTable
    by_cases lt : u.val ≤ i.val <;> omega

theorem Dup2Keep.peers {a d : PlatformState} (fr : Frame (Dup2Keep i) a.cpu.external d.cpu.external)
    (old : Assembly.Slice.PeerState i a) : Assembly.Slice.PeerState i d := by
  refine old.transfer ((Dup2Keep.owner fr).trans old.owned) ((Dup2Keep.mode fr i).trans old.mode)
    ⟨(Dup2Keep.control fr i 728 (.inl rfl)).trans old.active.root,?_,
      old.active.fx.frame (Dup2Keep.fx fr i)⟩ ?_
  · rw [Dup2Keep.control fr i 736 (.inr rfl)]
    exact old.active.fsLow
  · intro v ne
    exact ⟨Dup2Keep.held fr ne,Dup2Keep.fx fr v,fun off word => Dup2Keep.control fr v off word⟩

theorem resource_dup2Keep (hp : Assembly.Slice.ResourceBytes p) : Dup2Keep i p := by
  refine dup2Keep_low hp.records.input (hp.call i) ?_ ?_
  · unfold OutsideTable
    unfold Assembly.Slice.ResourceBytes Direct.UserAlloc.brkArea Window at hp
    rcases hp with g | ⟨v,h⟩ <;> omega
  · unfold Assembly.Slice.ResourceBytes Direct.UserAlloc.brkArea Window at hp
    rcases hp with g | ⟨v,h⟩ <;> omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
